//! Modular, voltage-aware hospital microgrid (`baugr` v0.7):
//!
//! - Every promise is implemented completely independently with its own payload type
//!   (`DcPower`, `AcPower`, `PowerRequest`, `DrawnPower`, `ResidualDraw`, `LocalDiesel`,
//!   `AuditEntry`) — ZERO monolithic `PromiseKind` enum and ZERO monolithic `GridBody` enum!
//! - Reusable agent components (`Mains`, `BatteryCell`, opaque `BatteryBank`, `PowerLoad`,
//!   `AuxSupply`, silent-listener `SiteAuditor`) compose cleanly via `PromiseGraph::merge`.
//! - General N-request / N-priority allocation (`wanted.min(remaining)`):
//!   - Ignores voltage-mismatched requests (`12 V` sensor ignored by `230 V` bank).
//!   - Even Priority 1 receives only a partial offer when total healthy supply < demand.
//!   - Partial loads dynamically draw exact residual shortfall from `AuxSupply`;
//!     strict loads refuse under-wattage offers and fire their local `230 V` diesel backup.
//! - Multiple independent `BatteryBank` instances (`bank_east`, `bank_west`) coexist
//!   in one `PromiseGraph<&'static str, bool>` with compile-time typed `PromiseHandle<B>`.
//!
//! Run with: `cargo run --example microgrid`

use std::collections::BTreeSet;

use baugr::{
    ContainmentError, Observed, Polarity, Promise, PromiseGraph, PromiseHandle, SstNode,
    directory_of, project_sst,
};

// ============================================================================
// Independent Payload Types (could live in completely separate crates!)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct DcPower {
    voltage: u16,
    watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AcPower {
    voltage: u16,
    watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PowerRequest {
    voltage: u16,
    watts: u32,
    priority: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DrawnPower {
    voltage: u16,
    watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ResidualPower {
    voltage: u16,
    watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct LocalDiesel {
    voltage: u16,
    watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AuditSummary {
    active_grants: usize,
    total_granted_watts: u32,
}

// ============================================================================
// Independent Promise Constructors (each promise is its own standalone thing!)
// ============================================================================

fn cell_power_promise(
    cell: &'static str,
    bank: &'static str,
    voltage: u16,
    watts: u32,
) -> Promise<&'static str, DcPower, bool> {
    Promise::fixed(
        cell,
        Polarity::Plus,
        BTreeSet::from([bank]),
        BTreeSet::from([bank]),
        DcPower { voltage, watts },
    )
}

fn ac_supply_promise(
    supplier: &'static str,
    targets: BTreeSet<&'static str>,
    voltage: u16,
    watts: u32,
) -> Promise<&'static str, AcPower, bool> {
    Promise::fixed(
        supplier,
        Polarity::Plus,
        targets.clone(),
        targets,
        AcPower { voltage, watts },
    )
}

fn power_request_promise(
    load: &'static str,
    bank: &'static str,
    voltage: u16,
    watts: u32,
    priority: u8,
) -> Promise<&'static str, PowerRequest, bool> {
    Promise::fixed(
        load,
        Polarity::Plus,
        BTreeSet::from([bank]),
        BTreeSet::from([bank]),
        PowerRequest {
            voltage,
            watts,
            priority,
        },
    )
}

/// Provider `+` grant emitted by a `BatteryBank` to `recipient` when upstream AC mains
/// fails and at least `min_cells` matching-DC-bus interior cells are healthy.
/// Allocates across ANY number N of voltage-matching requests via `wanted.min(remaining)`.
fn priority_grant_promise(
    bank: &'static str,
    bus_voltage: u16,
    output_voltage: u16,
    min_cells: usize,
    recipient: &'static str,
    auditor: &'static str,
) -> Promise<&'static str, AcPower, bool> {
    Promise::new(
        bank,
        Polarity::Plus,
        BTreeSet::from([recipient]),
        // Silent listener `auditor` is in `scope` but NOT in `target`!
        BTreeSet::from([recipient, auditor]),
        move |other| {
            other.polarity() == Polarity::Plus
                && other.target().contains(&bank)
                && (other.body_is::<DcPower>()
                    || other.body_is::<AcPower>()
                    || other.body_is::<PowerRequest>())
        },
        move |observed| {
            eval_priority_grant(output_voltage, bus_voltage, min_cells, recipient, observed)
        },
    )
}

fn eval_priority_grant(
    output_voltage: u16,
    bus_voltage: u16,
    min_cells: usize,
    recipient: &'static str,
    observed: &[Observed<'_, &'static str, bool>],
) -> Option<AcPower> {
    let mains_live = observed.iter().any(|o| {
        o.assessment
            && matches!(o.body::<AcPower>(), Some(p) if p.voltage == output_voltage && p.watts > 0)
    });
    if mains_live {
        return None;
    }

    let mut healthy_cells = 0usize;
    let mut total_watts = 0u32;
    for o in observed {
        if o.assessment
            && let Some(dc) = o.body::<DcPower>()
            && dc.voltage == bus_voltage
        {
            healthy_cells = healthy_cells.saturating_add(1);
            total_watts = total_watts.saturating_add(dc.watts);
        }
    }
    if healthy_cells < min_cells {
        return None;
    }

    let mut reqs: Vec<(u8, &'static str, u32)> = observed
        .iter()
        .filter_map(|o| {
            if o.assessment
                && let Some(req) = o.body::<PowerRequest>()
                && req.voltage == output_voltage
            {
                Some((req.priority, *o.promise.promiser(), req.watts))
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
        if agent == recipient {
            return (granted > 0).then_some(AcPower {
                voltage: output_voltage,
                watts: granted,
            });
        }
    }
    None
}

/// Consumer `-` acceptance of compatible `+AcPower` offers from targeted suppliers.
fn draw_power_promise(
    load: &'static str,
    suppliers: BTreeSet<&'static str>,
    scope: BTreeSet<&'static str>,
    voltage: u16,
    min_watts: u32,
    max_watts: u32,
) -> Promise<&'static str, DrawnPower, bool> {
    let sup_filter = suppliers.clone();
    Promise::new(
        load,
        Polarity::Minus,
        suppliers,
        scope,
        move |other| {
            other.polarity() == Polarity::Plus
                && other.target().contains(&load)
                && sup_filter.contains(other.promiser())
                && (other.body_is::<AcPower>() || other.body_is::<DcPower>())
        },
        move |observed: &[Observed<'_, _, bool>]| {
            let best = observed
                .iter()
                .filter_map(|o| {
                    if !o.assessment {
                        return None;
                    }
                    let (ov, ow) = o
                        .body::<AcPower>()
                        .map(|p| (p.voltage, p.watts))
                        .or_else(|| o.body::<DcPower>().map(|p| (p.voltage, p.watts)))?;
                    (ov == voltage && ow >= min_watts).then_some(ow.min(max_watts))
                })
                .max()?;
            Some(DrawnPower {
                voltage,
                watts: best,
            })
        },
    )
}

/// Consumer `-` residual draw from secondary `aux` supply for exact `wanted - received`.
fn residual_draw_promise(
    load: &'static str,
    primary_draw: PromiseHandle<DrawnPower>,
    aux: &'static str,
    voltage: u16,
    total_wanted: u32,
) -> Promise<&'static str, ResidualPower, bool> {
    Promise::new(
        load,
        Polarity::Minus,
        BTreeSet::from([aux]),
        BTreeSet::from([aux]),
        move |other| {
            other.is(&primary_draw)
                || (other.polarity() == Polarity::Plus
                    && *other.promiser() == aux
                    && other.target().contains(&load)
                    && other.body_is::<AcPower>())
        },
        move |observed: &[Observed<'_, _, bool>]| {
            let mut received = 0u32;
            let mut aux_avail = 0u32;
            for o in observed {
                if !o.assessment {
                    continue;
                }
                if let Some(drawn) = o.body::<DrawnPower>()
                    && drawn.voltage == voltage
                {
                    received = received.saturating_add(drawn.watts);
                }
                if let Some(ac) = o.body::<AcPower>()
                    && ac.voltage == voltage
                {
                    aux_avail = aux_avail.max(ac.watts);
                }
            }
            if received == 0 || received >= total_wanted || aux_avail == 0 {
                return None;
            }
            let deficit = total_wanted.saturating_sub(received).min(aux_avail);
            Some(ResidualPower {
                voltage,
                watts: deficit,
            })
        },
    )
}

/// Consumer `+` local diesel backup firing iff its primary `-DrawPower` is inactive.
fn failover_diesel_promise(
    load: &'static str,
    primary_draw: PromiseHandle<DrawnPower>,
    voltage: u16,
    watts: u32,
) -> Promise<&'static str, LocalDiesel, bool> {
    Promise::new(
        load,
        Polarity::Plus,
        BTreeSet::from([load]),
        BTreeSet::from([load]),
        move |other| other.is(&primary_draw),
        move |observed| {
            let primary_active = observed.iter().any(|o| o.assessment && o.is_active());
            (!primary_active).then_some(LocalDiesel { voltage, watts })
        },
    )
}

/// Silent-listener auditor observing `+AcPower` grants in its `scope` (never in `target`).
fn site_auditor_promise(auditor: &'static str) -> Promise<&'static str, AuditSummary, bool> {
    Promise::new(
        auditor,
        Polarity::Plus,
        BTreeSet::from([auditor]),
        BTreeSet::from([auditor]),
        move |other| {
            other.polarity() == Polarity::Plus
                && !other.target().contains(&auditor)
                && other.body_is::<AcPower>()
        },
        |observed| {
            let mut count = 0usize;
            let mut watts = 0u32;
            for o in observed {
                if o.assessment
                    && let Some(ac) = o.body::<AcPower>()
                {
                    count = count.saturating_add(1);
                    watts = watts.saturating_add(ac.watts);
                }
            }
            Some(AuditSummary {
                active_grants: count,
                total_granted_watts: watts,
            })
        },
    )
}

// ============================================================================
// Composable Opaque BatteryBank Subgraph Builder
// ============================================================================

struct BatteryBankSpec {
    name: &'static str,
    bus_voltage: u16,
    output_voltage: u16,
    min_cells: usize,
    cells: &'static [(&'static str, u32)],
}

struct BankSubgraph {
    graph: PromiseGraph<&'static str, bool>,
    grants: Vec<PromiseHandle<AcPower>>,
}

impl BatteryBankSpec {
    fn build(
        &self,
        recipients: &[&'static str],
        auditor: &'static str,
    ) -> Result<BankSubgraph, ContainmentError<&'static str>> {
        let mut g = PromiseGraph::new();
        g.set_opaque(self.name, true);

        for &(cell, watts) in self.cells {
            g.contain(self.name, cell)?;
            g.add_promise(cell_power_promise(cell, self.name, self.bus_voltage, watts));
        }

        let grants = recipients
            .iter()
            .map(|&recipient| {
                g.add_promise(priority_grant_promise(
                    self.name,
                    self.bus_voltage,
                    self.output_voltage,
                    self.min_cells,
                    recipient,
                    auditor,
                ))
            })
            .collect();

        Ok(BankSubgraph { graph: g, grants })
    }
}

struct SiteHandles {
    graph: PromiseGraph<&'static str, bool>,
    grant_hosp: PromiseHandle<AcPower>,
    grant_clinic: PromiseHandle<AcPower>,
    grant_lab: PromiseHandle<AcPower>,
    grant_dc: PromiseHandle<AcPower>,
    clinic_aux: PromiseHandle<ResidualPower>,
    clinic_diesel: PromiseHandle<LocalDiesel>,
    pierce_cell1: PromiseHandle<DrawnPower>,
    west_grant_lab: PromiseHandle<AcPower>,
    audit: PromiseHandle<AuditSummary>,
}

fn build_site(
    east_cells: &'static [(&'static str, u32)],
    clinic_min_watts: u32,
) -> Result<SiteHandles, ContainmentError<&'static str>> {
    let east_bank = BatteryBankSpec {
        name: "bank_east",
        bus_voltage: 48,
        output_voltage: 230,
        min_cells: 2,
        cells: east_cells,
    };
    let west_bank = BatteryBankSpec {
        name: "bank_west",
        bus_voltage: 48,
        output_voltage: 230,
        min_cells: 1,
        cells: &[("west_cell1", 600)],
    };

    let loads = ["hospital", "clinic", "lab", "dc_sensor"];
    let mut graph = PromiseGraph::new();
    let audit = graph.add_promise(site_auditor_promise("site_auditor"));

    let east = east_bank.build(&loads, "site_auditor")?;
    let west = west_bank.build(&["lab"], "site_auditor")?;
    graph.merge(east.graph)?;
    graph.merge(west.graph)?;
    let east_grants = east.grants;
    let west_grants = west.grants;

    let mains_targets = BTreeSet::from(["bank_east", "bank_west", "hospital", "clinic", "lab"]);
    graph.add_promise(ac_supply_promise("mains", mains_targets, 230, 5000));
    graph.add_promise(ac_supply_promise(
        "aux",
        BTreeSet::from(["clinic"]),
        230,
        500,
    ));

    // Load requests (including 12 V dc_sensor with priority 0 that 230 V bank must ignore!)
    graph.add_promise(power_request_promise("hospital", "bank_east", 230, 1000, 1));
    graph.add_promise(power_request_promise("clinic", "bank_east", 230, 800, 2));
    graph.add_promise(power_request_promise("lab", "bank_east", 230, 500, 3));
    graph.add_promise(power_request_promise("dc_sensor", "bank_east", 12, 50, 0));
    graph.add_promise(power_request_promise("lab", "bank_west", 230, 500, 1));

    // Hospital draw + illicit attempt to pierce opaque `bank_east` directly into `east_cell1`
    graph.add_promise(draw_power_promise(
        "hospital",
        BTreeSet::from(["mains", "bank_east"]),
        BTreeSet::from(["mains", "bank_east"]),
        230,
        1000,
        1000,
    ));
    let pierce_cell1 = graph.add_promise(draw_power_promise(
        "hospital",
        BTreeSet::from(["east_cell1"]),
        BTreeSet::from(["east_cell1"]),
        48,
        1,
        500,
    ));

    // Clinic primary draw + autonomous residual aux draw + autonomous local diesel failover
    let clinic_draw = graph.add_promise(draw_power_promise(
        "clinic",
        BTreeSet::from(["bank_east"]),
        BTreeSet::from(["bank_east", "aux"]),
        230,
        clinic_min_watts,
        800,
    ));
    let clinic_aux = graph.add_promise(residual_draw_promise(
        "clinic",
        clinic_draw,
        "aux",
        230,
        800,
    ));
    let clinic_diesel = graph.add_promise(failover_diesel_promise("clinic", clinic_draw, 230, 800));

    let [grant_hosp, grant_clinic, grant_lab, grant_dc]: [PromiseHandle<AcPower>; 4] = east_grants
        .try_into()
        .map_err(|_| ContainmentError::SelfContainment("bank_east"))?;
    let [west_grant_lab]: [PromiseHandle<AcPower>; 1] = west_grants
        .try_into()
        .map_err(|_| ContainmentError::SelfContainment("bank_west"))?;

    Ok(SiteHandles {
        graph,
        grant_hosp,
        grant_clinic,
        grant_lab,
        grant_dc,
        clinic_aux,
        clinic_diesel,
        pierce_cell1,
        west_grant_lab,
        audit,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Scenario 1: 2/3 cells alive (1600 W), 3 competing 230 V loads + 12 V sensor + second bank `west`.
    let site = build_site(
        &[
            ("east_cell1", 800),
            ("east_cell2", 800),
            ("east_cell3", 800),
        ],
        1,
    )?;
    let blackout = |obs: &&str, p: baugr::PromiseRef<'_, &str>| {
        !(*p.promiser() == "mains" || (*obs == "bank_east" && *p.promiser() == "east_cell1"))
    };
    let r = site.graph.resolve(blackout)?;
    if r.get(&site.grant_hosp)
        != Some(&AcPower {
            voltage: 230,
            watts: 1000,
        })
        || r.get(&site.grant_clinic)
            != Some(&AcPower {
                voltage: 230,
                watts: 600,
            })
        || r.get(&site.grant_lab).is_some()
        || r.get(&site.grant_dc).is_some()
        || r.get(&site.clinic_aux)
            != Some(&ResidualPower {
                voltage: 230,
                watts: 200,
            })
        || r.is_active(site.pierce_cell1)
        || r.get(&site.west_grant_lab)
            != Some(&AcPower {
                voltage: 230,
                watts: 500,
            })
        || r.get(&site.audit)
            != Some(&AuditSummary {
                active_grants: 3,
                total_granted_watts: 2100,
            })
    {
        return Err("unexpected scenario 1 microgrid resolution".into());
    }

    // Scenario 2: Severe degradation (2 x 400 W = 800 W) -> even Priority 1 gets a PARTIAL offer!
    let degraded = build_site(
        &[
            ("east_cell1", 400),
            ("east_cell2", 400),
            ("east_cell3", 400),
        ],
        800,
    )?;
    let rd = degraded.graph.resolve(blackout)?;
    if rd.get(&degraded.grant_hosp)
        != Some(&AcPower {
            voltage: 230,
            watts: 800,
        })
        || rd.get(&degraded.grant_clinic).is_some()
        || rd.get(&degraded.clinic_diesel)
            != Some(&LocalDiesel {
                voltage: 230,
                watts: 800,
            })
    {
        return Err("unexpected scenario 2 degraded microgrid resolution".into());
    }

    let sst = project_sst(&site.graph);
    let cone = sst.reverse_causal_cone(&SstNode::Promise(site.clinic_aux.id()));
    let dir = directory_of(&site.graph, &"bank_east");

    println!(
        "2/3 cells (1600W): hosp={:?}, clinic={:?}, lab_east={:?}, dc12v={:?}, aux={:?}, lab_west={:?}, audit={:?}",
        r.get(&site.grant_hosp),
        r.get(&site.grant_clinic),
        r.get(&site.grant_lab),
        r.get(&site.grant_dc),
        r.get(&site.clinic_aux),
        r.get(&site.west_grant_lab),
        r.get(&site.audit),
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
