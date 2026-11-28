//! Agent-centric, voltage-aware hospital microgrid (`baugr` v0.6):
//!
//! - Composable agent structs (`Mains`, `BatteryCell`, opaque `BatteryBank`,
//!   `PowerLoad`, `AuxSupply`, silent-listener `Auditor`) composed via `PromiseGraph::merge`.
//! - Every power/cell/request/diesel promise carries explicit `voltage`.
//! - General N-request / N-priority allocation (`wanted.min(remaining)`):
//!   - Ignores voltage-mismatched requests (`12 V` sensor ignored by `230 V` bank).
//!   - Even Priority 1 receives only a partial offer when total healthy supply < demand.
//!   - Partial loads dynamically draw their exact residual shortfall from `AuxSupply`;
//!     strict loads refuse under-wattage offers and fire their local `230 V` diesel backup.
//! - Multiple independent `BatteryBank` instances (`bank_east`, `bank_west`) coexist
//!   cleanly in one `PromiseGraph` with zero hardcoded promise IDs or central `BodyAlgebra`.
//!
//! Run with: `cargo run --example microgrid`

use std::collections::BTreeSet;

use baugr::{
    ContainmentError, Polarity, Promise, PromiseGraph, SstNode, directory_of, project_sst,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum GridAgent {
    Mains(&'static str),
    Aux(&'static str),
    Cell {
        bank: &'static str,
        slot: u8,
        voltage: u16,
        watts: u32,
    },
    Bank {
        name: &'static str,
        bus_voltage: u16,
        output_voltage: u16,
        min_cells: usize,
    },
    Load {
        name: &'static str,
        voltage: u16,
        wanted_watts: u32,
        min_watts: u32,
        priority: u8,
    },
    Auditor(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum GridBody {
    CellPower {
        voltage: u16,
        watts: u32,
    },
    Power {
        voltage: u16,
        watts: u32,
    },
    Request {
        voltage: u16,
        watts: u32,
        priority: u8,
    },
    LocalDiesel {
        voltage: u16,
        watts: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum PromiseKind {
    Fixed(GridBody),
    /// Provider `+` grant emitted by a `BatteryBank` to a specific recipient when mains fails
    /// and at least `min_cells` matching-bus-voltage interior cells are healthy.
    PriorityGrant {
        output_voltage: u16,
        bus_voltage: u16,
        min_cells: usize,
        recipient: GridAgent,
    },
    /// Consumer `-` acceptance of compatible `+Power` offers from targeted suppliers.
    DrawPower {
        voltage: u16,
        min_watts: u32,
        max_watts: u32,
    },
    /// Consumer `-` residual draw from secondary `Aux` supply for exact `wanted - received`.
    ResidualDraw {
        voltage: u16,
        total_wanted: u32,
    },
    /// Consumer `+` local diesel backup firing iff its primary `-DrawPower` is inactive.
    FailoverDiesel {
        voltage: u16,
        watts: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct GridPromise {
    promiser: GridAgent,
    polarity: Polarity,
    target: BTreeSet<GridAgent>,
    scope: BTreeSet<GridAgent>,
    kind: PromiseKind,
}

impl Promise for GridPromise {
    type Agent = GridAgent;
    type Body = GridBody;
    type Assessment = bool;

    fn promiser(&self) -> &GridAgent {
        &self.promiser
    }

    fn polarity(&self) -> Polarity {
        self.polarity
    }

    fn target(&self) -> &BTreeSet<GridAgent> {
        &self.target
    }

    fn scope(&self) -> &BTreeSet<GridAgent> {
        &self.scope
    }

    fn observes(&self, other: &Self) -> bool {
        if other == self {
            return false;
        }
        match &self.kind {
            PromiseKind::Fixed(_) => false,
            PromiseKind::PriorityGrant { .. } => {
                other.polarity == Polarity::Plus
                    && other.target.contains(&self.promiser)
                    && matches!(
                        other.kind,
                        PromiseKind::Fixed(
                            GridBody::CellPower { .. }
                                | GridBody::Power { .. }
                                | GridBody::Request { .. }
                        )
                    )
            }
            PromiseKind::DrawPower { .. } => {
                other.polarity == Polarity::Plus
                    && other.target.contains(&self.promiser)
                    && self.target.contains(&other.promiser)
                    && matches!(
                        other.kind,
                        PromiseKind::Fixed(GridBody::Power { .. } | GridBody::CellPower { .. })
                            | PromiseKind::PriorityGrant { .. }
                    )
            }
            PromiseKind::ResidualDraw { .. } => {
                (other.promiser == self.promiser
                    && matches!(other.kind, PromiseKind::DrawPower { .. }))
                    || (other.polarity == Polarity::Plus
                        && other.target.contains(&self.promiser)
                        && self.target.contains(&other.promiser)
                        && matches!(other.kind, PromiseKind::Fixed(GridBody::Power { .. })))
            }
            PromiseKind::FailoverDiesel { .. } => {
                other.promiser == self.promiser
                    && matches!(other.kind, PromiseKind::DrawPower { .. })
            }
        }
    }

    fn eval(&self, observed: &[(&Self, Option<&GridBody>, bool)]) -> Option<GridBody> {
        match &self.kind {
            PromiseKind::Fixed(body) => Some(body.clone()),
            PromiseKind::PriorityGrant {
                output_voltage,
                bus_voltage,
                min_cells,
                recipient,
            } => eval_priority_grant(
                *output_voltage,
                *bus_voltage,
                *min_cells,
                recipient,
                observed,
            ),
            PromiseKind::DrawPower {
                voltage,
                min_watts,
                max_watts,
            } => eval_draw_power(*voltage, *min_watts, *max_watts, observed),
            PromiseKind::ResidualDraw {
                voltage,
                total_wanted,
            } => eval_residual_draw(*voltage, *total_wanted, observed),
            PromiseKind::FailoverDiesel { voltage, watts } => {
                let primary_active = observed
                    .iter()
                    .any(|(_, body, kept)| body.is_some() && *kept);
                (!primary_active).then_some(GridBody::LocalDiesel {
                    voltage: *voltage,
                    watts: *watts,
                })
            }
        }
    }
}

fn eval_priority_grant(
    output_voltage: u16,
    bus_voltage: u16,
    min_cells: usize,
    recipient: &GridAgent,
    observed: &[(&GridPromise, Option<&GridBody>, bool)],
) -> Option<GridBody> {
    // Stay in standby if any upstream mains power at our output voltage is assessed healthy.
    let mains_live = observed.iter().any(|(_, body, kept)| {
        *kept && matches!(body, Some(GridBody::Power { voltage, watts }) if *voltage == output_voltage && *watts > 0)
    });
    if mains_live {
        return None;
    }

    // Sum healthy interior cells matching this bank's DC bus voltage.
    let mut healthy_cells = 0usize;
    let mut total_watts = 0u32;
    for (_, body, kept) in observed {
        if *kept
            && let Some(GridBody::CellPower { voltage, watts }) = body
            && *voltage == bus_voltage
        {
            healthy_cells = healthy_cells.saturating_add(1);
            total_watts = total_watts.saturating_add(*watts);
        }
    }
    if healthy_cells < min_cells {
        return None;
    }

    // Gather ANY number of kept requests matching `output_voltage` and allocate by priority.
    // Even the highest-priority requester gets `wanted.min(remaining)` (never more than supply).
    let mut reqs: Vec<(u8, &GridAgent, u32)> = observed
        .iter()
        .filter_map(|(pr, body, kept)| {
            if *kept
                && let Some(GridBody::Request {
                    voltage,
                    watts,
                    priority,
                }) = body
                && *voltage == output_voltage
            {
                Some((*priority, &pr.promiser, *watts))
            } else {
                None
            }
        })
        .collect();
    reqs.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));

    let mut remaining = total_watts;
    for (_, agent, wanted) in reqs {
        let granted = wanted.min(remaining);
        remaining = remaining.saturating_sub(granted);
        if *agent == *recipient {
            return (granted > 0).then_some(GridBody::Power {
                voltage: output_voltage,
                watts: granted,
            });
        }
    }
    None
}

fn eval_draw_power(
    voltage: u16,
    min_watts: u32,
    max_watts: u32,
    observed: &[(&GridPromise, Option<&GridBody>, bool)],
) -> Option<GridBody> {
    let best = observed
        .iter()
        .filter_map(|(_, body, kept)| {
            if *kept
                && let Some(GridBody::Power {
                    voltage: ov,
                    watts: ow,
                }) = body
                && *ov == voltage
                && *ow >= min_watts
            {
                Some((*ow).min(max_watts))
            } else {
                None
            }
        })
        .max()?;
    Some(GridBody::Power {
        voltage,
        watts: best,
    })
}

fn eval_residual_draw(
    voltage: u16,
    total_wanted: u32,
    observed: &[(&GridPromise, Option<&GridBody>, bool)],
) -> Option<GridBody> {
    let mut received = 0u32;
    let mut aux_avail = 0u32;
    for (pr, body, kept) in observed {
        if !*kept {
            continue;
        }
        match (&pr.kind, body) {
            (PromiseKind::DrawPower { .. }, Some(GridBody::Power { voltage: v, watts }))
                if *v == voltage =>
            {
                received = received.saturating_add(*watts);
            }
            (
                PromiseKind::Fixed(GridBody::Power { .. }),
                Some(GridBody::Power { voltage: v, watts }),
            ) if *v == voltage => {
                aux_avail = aux_avail.max(*watts);
            }
            _ => {}
        }
    }
    if received == 0 || received >= total_wanted || aux_avail == 0 {
        return None;
    }
    let deficit = total_wanted.saturating_sub(received).min(aux_avail);
    Some(GridBody::Power {
        voltage,
        watts: deficit,
    })
}

/// Composable opaque battery bank superagent builder.
fn build_bank_subgraph(
    bank: &GridAgent,
    cell_watts: &[u32],
    recipients: &[GridAgent],
    auditor: &GridAgent,
) -> Result<(PromiseGraph<GridPromise>, Vec<GridPromise>), ContainmentError<GridAgent>> {
    let GridAgent::Bank {
        name,
        bus_voltage,
        output_voltage,
        min_cells,
    } = *bank
    else {
        return Ok((PromiseGraph::new(), Vec::new()));
    };

    let mut g = PromiseGraph::new();
    g.set_opaque(bank.clone(), true);

    for (idx, &watts) in cell_watts.iter().enumerate() {
        let slot = u8::try_from(idx.saturating_add(1)).unwrap_or(u8::MAX);
        let cell = GridAgent::Cell {
            bank: name,
            slot,
            voltage: bus_voltage,
            watts,
        };
        g.contain(bank.clone(), cell.clone())?;
        g.add_promise(GridPromise {
            promiser: cell,
            polarity: Polarity::Plus,
            target: BTreeSet::from([bank.clone()]),
            scope: BTreeSet::from([bank.clone()]),
            kind: PromiseKind::Fixed(GridBody::CellPower {
                voltage: bus_voltage,
                watts,
            }),
        });
    }

    let mut grants = Vec::new();
    for recipient in recipients {
        let grant = GridPromise {
            promiser: bank.clone(),
            polarity: Polarity::Plus,
            target: BTreeSet::from([recipient.clone()]),
            // Silent listener `auditor` is in `scope` but NOT in `target`!
            scope: BTreeSet::from([recipient.clone(), auditor.clone()]),
            kind: PromiseKind::PriorityGrant {
                output_voltage,
                bus_voltage,
                min_cells,
                recipient: recipient.clone(),
            },
        };
        g.add_promise(grant.clone());
        grants.push(grant);
    }

    Ok((g, grants))
}

struct SiteHandles {
    graph: PromiseGraph<GridPromise>,
    mains: GridAgent,
    bank_east: GridAgent,
    cell1_east: GridAgent,
    grant_hosp: GridPromise,
    grant_clinic: GridPromise,
    grant_lab: GridPromise,
    grant_dc: GridPromise,
    clinic_aux: GridPromise,
    clinic_diesel: GridPromise,
    pierce_cell1: GridPromise,
    west_grant_lab: GridPromise,
}

struct SiteAgents {
    mains: GridAgent,
    aux: GridAgent,
    auditor: GridAgent,
    bank_east: GridAgent,
    bank_west: GridAgent,
    cell1_east: GridAgent,
    loads: [GridAgent; 4], // [hospital, clinic, lab, dc_sensor]
}

impl SiteAgents {
    fn new(east_cells: &[u32], clinic_min_watts: u32) -> Self {
        Self {
            mains: GridAgent::Mains("mains"),
            aux: GridAgent::Aux("aux"),
            auditor: GridAgent::Auditor("site_auditor"),
            bank_east: GridAgent::Bank {
                name: "east",
                bus_voltage: 48,
                output_voltage: 230,
                min_cells: 2,
            },
            bank_west: GridAgent::Bank {
                name: "west",
                bus_voltage: 48,
                output_voltage: 230,
                min_cells: 1,
            },
            cell1_east: GridAgent::Cell {
                bank: "east",
                slot: 1,
                voltage: 48,
                watts: east_cells.first().copied().unwrap_or(0),
            },
            loads: [
                GridAgent::Load {
                    name: "hospital",
                    voltage: 230,
                    wanted_watts: 1000,
                    min_watts: 1000,
                    priority: 1,
                },
                GridAgent::Load {
                    name: "clinic",
                    voltage: 230,
                    wanted_watts: 800,
                    min_watts: clinic_min_watts,
                    priority: 2,
                },
                GridAgent::Load {
                    name: "lab",
                    voltage: 230,
                    wanted_watts: 500,
                    min_watts: 500,
                    priority: 3,
                },
                GridAgent::Load {
                    name: "dc_sensor",
                    voltage: 12,
                    wanted_watts: 50,
                    min_watts: 50,
                    priority: 0,
                },
            ],
        }
    }
}

fn add_load_promises(
    graph: &mut PromiseGraph<GridPromise>,
    a: &SiteAgents,
    clinic_min_watts: u32,
) -> (GridPromise, GridPromise, GridPromise) {
    let [hospital, clinic, lab, _dc] = &a.loads;

    for load in &a.loads {
        if let GridAgent::Load {
            voltage,
            wanted_watts,
            priority,
            ..
        } = *load
        {
            graph.add_promise(GridPromise {
                promiser: load.clone(),
                polarity: Polarity::Plus,
                target: BTreeSet::from([a.bank_east.clone()]),
                scope: BTreeSet::from([a.bank_east.clone()]),
                kind: PromiseKind::Fixed(GridBody::Request {
                    voltage,
                    watts: wanted_watts,
                    priority,
                }),
            });
        }
    }
    graph.add_promise(GridPromise {
        promiser: lab.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([a.bank_west.clone()]),
        scope: BTreeSet::from([a.bank_west.clone()]),
        kind: PromiseKind::Fixed(GridBody::Request {
            voltage: 230,
            watts: 500,
            priority: 1,
        }),
    });

    graph.add_promise(GridPromise {
        promiser: hospital.clone(),
        polarity: Polarity::Minus,
        target: BTreeSet::from([a.mains.clone(), a.bank_east.clone()]),
        scope: BTreeSet::from([a.mains.clone(), a.bank_east.clone()]),
        kind: PromiseKind::DrawPower {
            voltage: 230,
            min_watts: 1000,
            max_watts: 1000,
        },
    });
    let pierce_cell1 = GridPromise {
        promiser: hospital.clone(),
        polarity: Polarity::Minus,
        target: BTreeSet::from([a.cell1_east.clone()]),
        scope: BTreeSet::from([a.cell1_east.clone()]),
        kind: PromiseKind::DrawPower {
            voltage: 48,
            min_watts: 1,
            max_watts: 500,
        },
    };
    graph.add_promise(pierce_cell1.clone());

    graph.add_promise(GridPromise {
        promiser: clinic.clone(),
        polarity: Polarity::Minus,
        target: BTreeSet::from([a.bank_east.clone()]),
        scope: BTreeSet::from([a.bank_east.clone(), a.aux.clone()]),
        kind: PromiseKind::DrawPower {
            voltage: 230,
            min_watts: clinic_min_watts,
            max_watts: 800,
        },
    });
    let clinic_aux = GridPromise {
        promiser: clinic.clone(),
        polarity: Polarity::Minus,
        target: BTreeSet::from([a.aux.clone()]),
        scope: BTreeSet::from([a.aux.clone()]),
        kind: PromiseKind::ResidualDraw {
            voltage: 230,
            total_wanted: 800,
        },
    };
    graph.add_promise(clinic_aux.clone());
    let clinic_diesel = GridPromise {
        promiser: clinic.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([clinic.clone()]),
        scope: BTreeSet::from([clinic.clone()]),
        kind: PromiseKind::FailoverDiesel {
            voltage: 230,
            watts: 800,
        },
    };
    graph.add_promise(clinic_diesel.clone());

    (pierce_cell1, clinic_aux, clinic_diesel)
}

fn build_site(
    east_cells: &[u32],
    clinic_min_watts: u32,
) -> Result<SiteHandles, ContainmentError<GridAgent>> {
    let a = SiteAgents::new(east_cells, clinic_min_watts);
    let [hospital, clinic, lab, _dc] = &a.loads;

    let mut graph = PromiseGraph::new();
    graph.add_agent(a.auditor.clone());

    let (east_g, east_grants) =
        build_bank_subgraph(&a.bank_east, east_cells, &a.loads, &a.auditor)?;
    let (west_g, west_grants) =
        build_bank_subgraph(&a.bank_west, &[600], std::slice::from_ref(lab), &a.auditor)?;
    graph.merge(east_g)?;
    graph.merge(west_g)?;

    let mains_targets = BTreeSet::from([
        a.bank_east.clone(),
        a.bank_west.clone(),
        hospital.clone(),
        clinic.clone(),
        lab.clone(),
    ]);
    graph.add_promise(GridPromise {
        promiser: a.mains.clone(),
        polarity: Polarity::Plus,
        target: mains_targets.clone(),
        scope: mains_targets,
        kind: PromiseKind::Fixed(GridBody::Power {
            voltage: 230,
            watts: 5000,
        }),
    });
    graph.add_promise(GridPromise {
        promiser: a.aux.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([clinic.clone()]),
        scope: BTreeSet::from([clinic.clone()]),
        kind: PromiseKind::Fixed(GridBody::Power {
            voltage: 230,
            watts: 500,
        }),
    });

    let (pierce_cell1, clinic_aux, clinic_diesel) =
        add_load_promises(&mut graph, &a, clinic_min_watts);

    let [grant_hosp, grant_clinic, grant_lab, grant_dc]: [GridPromise; 4] = east_grants
        .try_into()
        .map_err(|_| ContainmentError::SelfContainment(a.bank_east.clone()))?;
    let [west_grant_lab]: [GridPromise; 1] = west_grants
        .try_into()
        .map_err(|_| ContainmentError::SelfContainment(a.bank_west.clone()))?;

    Ok(SiteHandles {
        graph,
        mains: a.mains,
        bank_east: a.bank_east,
        cell1_east: a.cell1_east,
        grant_hosp,
        grant_clinic,
        grant_lab,
        grant_dc,
        clinic_aux,
        clinic_diesel,
        pierce_cell1,
        west_grant_lab,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Scenario 1: 2/3 cells alive (1600 W), 3 competing 230 V loads + 12 V sensor + second bank `west`.
    let site = build_site(&[800, 800, 800], 1)?;
    let blackout = |obs: &GridAgent, p: &GridPromise| {
        !(p.promiser == site.mains || (*obs == site.bank_east && p.promiser == site.cell1_east))
    };
    let r = site.graph.resolve(blackout)?;
    if r.get(&site.grant_hosp)
        != Some(&GridBody::Power {
            voltage: 230,
            watts: 1000,
        })
        || r.get(&site.grant_clinic)
            != Some(&GridBody::Power {
                voltage: 230,
                watts: 600,
            })
        || r.get(&site.grant_lab).is_some()
        || r.get(&site.grant_dc).is_some()
        || r.get(&site.clinic_aux)
            != Some(&GridBody::Power {
                voltage: 230,
                watts: 200,
            })
        || r.is_active(&site.pierce_cell1)
        || r.get(&site.west_grant_lab)
            != Some(&GridBody::Power {
                voltage: 230,
                watts: 500,
            })
    {
        return Err("unexpected scenario 1 microgrid resolution".into());
    }

    // Scenario 2: Severe degradation (2 x 400 W = 800 W) -> even Priority 1 gets a PARTIAL offer!
    let degraded = build_site(&[400, 400, 400], 800)?;
    let degraded_blackout = |obs: &GridAgent, p: &GridPromise| {
        !(p.promiser == degraded.mains
            || (*obs == degraded.bank_east && p.promiser == degraded.cell1_east))
    };
    let rd = degraded.graph.resolve(degraded_blackout)?;
    if rd.get(&degraded.grant_hosp)
        != Some(&GridBody::Power {
            voltage: 230,
            watts: 800,
        })
        || rd.get(&degraded.grant_clinic).is_some()
        || rd.get(&degraded.clinic_diesel)
            != Some(&GridBody::LocalDiesel {
                voltage: 230,
                watts: 800,
            })
    {
        return Err("unexpected scenario 2 degraded microgrid resolution".into());
    }

    let sst = project_sst(&site.graph);
    let cone = sst.reverse_causal_cone(&SstNode::Promise(site.clinic_aux.clone()));
    let dir = directory_of(&site.graph, &site.bank_east);

    println!(
        "2/3 cells (1600W): hosp={:?}, clinic={:?}, lab_east={:?}, dc12v={:?}, aux={:?}, lab_west={:?}",
        r.get(&site.grant_hosp),
        r.get(&site.grant_clinic),
        r.get(&site.grant_lab),
        r.get(&site.grant_dc),
        r.get(&site.clinic_aux),
        r.get(&site.west_grant_lab),
    );
    println!(
        "Degraded (800W): prio1_hosp_partial={:?}, strict_clinic_diesel={:?}",
        rd.get(&degraded.grant_hosp),
        rd.get(&degraded.clinic_diesel),
    );
    println!(
        "Spacetime & Superagent: J^-(clinic_aux)={} nodes, bank_east dir={} interior/{} surface",
        cone.len(),
        dir.interior_promises.len(),
        dir.surface_promises.len(),
    );
    Ok(())
}
