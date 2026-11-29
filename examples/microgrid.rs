//! Modular, voltage-aware hospital microgrid (`baugr` v0.8 — Bilateral Promise Law):
//!
//! - Every promise is implemented completely independently with its own payload type
//!   (`DcPower`, `AcPower`, `PowerRequest`, `MainsSense`, `AcceptedRequests`,
//!   `DrawnPower`, `ResidualPower`, `LocalDiesel`) — ZERO `PromiseKind` or `GridBody` enum!
//! - True Bergstra–Burgess Conditional Promise Law (`+b | -c`):
//!   each `BatteryBank` explicitly declares `-sense_mains` (targeting `mains`) and
//!   `-recv_reqs` (targeting loads) once, then conditions its `+priority_grant` offers
//!   on its own `-` promises and interior `48 V` cells (`inBoundary` emergence).
//! - General N-request / N-priority allocation (`wanted.min(remaining)`):
//!   - Ignores voltage-mismatched requests (`12 V` sensor ignored by `230 V` bank).
//!   - Even Priority 1 receives only a partial offer when healthy supply < demand.
//!   - Partial loads dynamically draw exact residual shortfall from `aux`; strict loads
//!     refuse under-wattage offers and fire their local `230 V` diesel backup.
//! - Target vs. Scope enforcement: silent-listener `site_auditor` witnesses grants via
//!   `can_observe` (`scope \ target`), while an untargeted hijack attempt by `site_auditor`
//!   to draw power from `grant_hosp` is mechanically blocked by the kernel!
//!
//! Run with: `cargo run --example microgrid`

use baugr::{
    ContainmentError, Diagnostic, Observations, Polarity, Promise, PromiseGraph, PromiseHandle,
    SstNode, directory_of, project_sst,
};

// ============================================================================
// Independent Payload Types (each can live in its own crate)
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
struct MainsSense;

#[derive(Clone, Debug, PartialEq, Eq)]
struct AcceptedRequests(Vec<(u8, &'static str, u32)>);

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

// ============================================================================
// Independent Promise Constructors (kernel enforces bilateral + / - & target!)
// ============================================================================

fn cell_power_promise(
    cell: &'static str,
    bank: &'static str,
    voltage: u16,
    watts: u32,
) -> Promise<&'static str, DcPower, bool> {
    Promise::fixed(cell, Polarity::Plus, [bank], DcPower { voltage, watts })
}

fn ac_supply_promise(
    supplier: &'static str,
    targets: impl IntoIterator<Item = &'static str>,
    voltage: u16,
    watts: u32,
) -> Promise<&'static str, AcPower, bool> {
    Promise::fixed(
        supplier,
        Polarity::Plus,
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
        [bank],
        PowerRequest {
            voltage,
            watts,
            priority,
        },
    )
}

/// Bank's explicit `-` acceptance sensing upstream AC mains (Conditional Promise Law).
/// Extends visibility `scope` to downstream `recipients` for Burgess Complete Information!
fn sense_mains_promise(
    bank: &'static str,
    mains: &'static str,
    output_voltage: u16,
    recipients: &[&'static str],
) -> Promise<&'static str, MainsSense, bool> {
    Promise::new(
        bank,
        Polarity::Minus,
        [mains],
        move |other| *other.promiser() == mains && other.body_is::<AcPower>(),
        move |obs: Observations<'_, _, bool>| {
            obs.of::<AcPower>()
                .any(|(p, o)| o.assessment && p.voltage == output_voltage && p.watts > 0)
                .then_some(MainsSense)
        },
    )
    .also_visible_to(recipients.iter().copied())
}

/// Bank's explicit `-` acceptance collecting & priority-sorting voltage-matching requests ONCE.
fn recv_requests_promise(
    bank: &'static str,
    output_voltage: u16,
    recipients: &[&'static str],
) -> Promise<&'static str, AcceptedRequests, bool> {
    Promise::new(
        bank,
        Polarity::Minus,
        recipients.iter().copied(),
        |other| other.body_is::<PowerRequest>(),
        move |obs: Observations<'_, _, bool>| {
            let mut reqs: Vec<(u8, &'static str, u32)> = obs
                .of::<PowerRequest>()
                .filter(|(req, o)| o.assessment && req.voltage == output_voltage)
                .map(|(req, o)| (req.priority, *o.promiser(), req.watts))
                .collect();
            reqs.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));
            Some(AcceptedRequests(reqs))
        },
    )
}

/// Provider `+` grant conditioned strictly on the bank's OWN `-sense_mains`, OWN `-recv_reqs`,
/// and interior `48 V` cells (`inBoundary` emergence). Allocates via `wanted.min(remaining)`.
fn priority_grant_promise(
    spec: &BatteryBankSpec,
    sense_mains: PromiseHandle<MainsSense>,
    recv_reqs: PromiseHandle<AcceptedRequests>,
    recipient: &'static str,
    auditor: &'static str,
) -> Promise<&'static str, AcPower, bool> {
    let (bus_voltage, output_voltage, min_cells) =
        (spec.bus_voltage, spec.output_voltage, spec.min_cells);
    Promise::new(
        spec.name,
        Polarity::Plus,
        [recipient],
        move |other| other.is(sense_mains) || other.is(recv_reqs) || other.body_is::<DcPower>(),
        move |obs: Observations<'_, _, bool>| {
            if obs.get(sense_mains).is_some_and(|(_, o)| o.assessment) {
                return None;
            }
            let (healthy_cells, total_watts) = obs
                .of::<DcPower>()
                .filter(|(dc, o)| o.assessment && dc.voltage == bus_voltage)
                .fold((0usize, 0u32), |(cells, watts), (dc, _)| {
                    (cells.saturating_add(1), watts.saturating_add(dc.watts))
                });
            if healthy_cells < min_cells {
                return None;
            }
            let (accepted, o) = obs.get(recv_reqs)?;
            if !o.assessment {
                return None;
            }

            let mut remaining = total_watts;
            for &(_, agent, wanted) in &accepted.0 {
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
        },
    )
    // Silent listener `auditor` is in `scope` (can observe) but NOT in `target` (cannot bind)!
    .also_visible_to([auditor])
}

/// Consumer `-` acceptance of compatible `+AcPower` / `+DcPower` offers (bilateral enforced by kernel).
fn draw_power_promise(
    load: &'static str,
    suppliers: impl IntoIterator<Item = &'static str>,
    voltage: u16,
    min_watts: u32,
    max_watts: u32,
) -> Promise<&'static str, DrawnPower, bool> {
    Promise::new(
        load,
        Polarity::Minus,
        suppliers,
        |other| other.body_is::<AcPower>() || other.body_is::<DcPower>(),
        move |obs: Observations<'_, _, bool>| {
            let best = obs
                .of::<AcPower>()
                .map(|(p, o)| (p.voltage, p.watts, o))
                .chain(obs.of::<DcPower>().map(|(p, o)| (p.voltage, p.watts, o)))
                .filter_map(|(ov, ow, o)| {
                    (o.assessment && ov == voltage && ow >= min_watts).then_some(ow.min(max_watts))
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
        [aux],
        move |other| other.is(primary_draw) || other.body_is::<AcPower>(),
        move |obs: Observations<'_, _, bool>| {
            let (drawn, o) = obs.get(primary_draw)?;
            if !o.assessment
                || drawn.voltage != voltage
                || drawn.watts == 0
                || drawn.watts >= total_wanted
            {
                return None;
            }
            let aux_avail = obs
                .of::<AcPower>()
                .filter(|(ac, o)| o.assessment && ac.voltage == voltage)
                .map(|(ac, _)| ac.watts)
                .max()?;
            let deficit = total_wanted.saturating_sub(drawn.watts).min(aux_avail);
            (deficit > 0).then_some(ResidualPower {
                voltage,
                watts: deficit,
            })
        },
    )
}

/// Consumer `+` local diesel backup firing iff its own primary `-DrawPower` is inactive.
fn failover_diesel_promise(
    load: &'static str,
    primary_draw: PromiseHandle<DrawnPower>,
    voltage: u16,
    watts: u32,
) -> Promise<&'static str, LocalDiesel, bool> {
    Promise::new(
        load,
        Polarity::Plus,
        [load],
        move |other| other.is(primary_draw),
        move |obs: Observations<'_, _, bool>| {
            let primary_active = obs.get(primary_draw).is_some_and(|(_, o)| o.assessment);
            (!primary_active).then_some(LocalDiesel { voltage, watts })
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
        mains: &'static str,
        recipients: &[&'static str],
        auditor: &'static str,
    ) -> Result<BankSubgraph, ContainmentError<&'static str>> {
        let mut g = PromiseGraph::new();
        g.set_opaque(self.name, true);

        for &(cell, watts) in self.cells {
            g.contain(self.name, cell)?;
            g.add_promise(cell_power_promise(cell, self.name, self.bus_voltage, watts));
        }

        let sense = g.add_promise(sense_mains_promise(
            self.name,
            mains,
            self.output_voltage,
            recipients,
        ));
        let recv = g.add_promise(recv_requests_promise(
            self.name,
            self.output_voltage,
            recipients,
        ));
        let grants = recipients
            .iter()
            .map(|&recipient| {
                g.add_promise(priority_grant_promise(
                    self, sense, recv, recipient, auditor,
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
    auditor_hijack: PromiseHandle<DrawnPower>,
    west_grant_lab: PromiseHandle<AcPower>,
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
    graph.add_agent("site_auditor");

    let east = east_bank.build("mains", &loads, "site_auditor")?;
    let west = west_bank.build("mains", &["lab"], "site_auditor")?;
    graph.merge(east.graph)?;
    graph.merge(west.graph)?;

    let mains_targets = ["bank_east", "bank_west", "hospital", "clinic", "lab"];
    graph.add_promise(ac_supply_promise("mains", mains_targets, 230, 5000));
    graph.add_promise(ac_supply_promise("aux", ["clinic"], 230, 500));

    // Load requests (including 12 V dc_sensor with priority 0 that 230 V bank must ignore!)
    graph.add_promise(power_request_promise("hospital", "bank_east", 230, 1000, 1));
    graph.add_promise(power_request_promise("clinic", "bank_east", 230, 800, 2));
    graph.add_promise(power_request_promise("lab", "bank_east", 230, 500, 3));
    graph.add_promise(power_request_promise("dc_sensor", "bank_east", 12, 50, 0));
    graph.add_promise(power_request_promise("lab", "bank_west", 230, 500, 1));

    // Hospital draw + illicit attempt to pierce opaque `bank_east` directly into `east_cell1`
    graph.add_promise(draw_power_promise(
        "hospital",
        ["mains", "bank_east"],
        230,
        1000,
        1000,
    ));
    let pierce_cell1 =
        graph.add_promise(draw_power_promise("hospital", ["east_cell1"], 48, 1, 500));

    // Silent listener `site_auditor` is in `scope` of grants, NOT in `target`:
    // attempting to bind and draw power MUST be mechanically blocked by target enforcement!
    let auditor_hijack = graph.add_promise(draw_power_promise(
        "site_auditor",
        ["bank_east"],
        230,
        1,
        1000,
    ));

    // Clinic primary draw (`aux` added to `scope` for Complete Information) + residual + diesel
    let clinic_draw = graph.add_promise(
        draw_power_promise("clinic", ["bank_east"], 230, clinic_min_watts, 800)
            .also_visible_to(["aux"]),
    );
    let clinic_aux = graph.add_promise(residual_draw_promise(
        "clinic",
        clinic_draw,
        "aux",
        230,
        800,
    ));
    let clinic_diesel = graph.add_promise(failover_diesel_promise("clinic", clinic_draw, 230, 800));

    let [grant_hosp, grant_clinic, grant_lab, grant_dc]: [PromiseHandle<AcPower>; 4] = east
        .grants
        .try_into()
        .map_err(|_| ContainmentError::SelfContainment("bank_east"))?;
    let [west_grant_lab]: [PromiseHandle<AcPower>; 1] = west
        .grants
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
        auditor_hijack,
        west_grant_lab,
    })
}

fn verify_site_lint(site: &SiteHandles) -> Result<(), Box<dyn std::error::Error>> {
    let diags = site.graph.lint();
    if diags.len() != 1
        || !matches!(
            diags.first(),
            Some(Diagnostic::TargetBehindOpaqueWall {
                promise,
                target: "east_cell1",
            }) if *promise == site.pierce_cell1.id()
        )
    {
        return Err(format!("unexpected lint diagnostics: {diags:?}").into());
    }
    Ok(())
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
    // Static lint flags ONLY the intentional `pierce_cell1` opaque-wall violation!
    verify_site_lint(&site)?;

    let blackout = |obs: &&str, p: baugr::PromiseRef<'_, &str>| {
        !(*p.promiser() == "mains" || (*obs == "bank_east" && *p.promiser() == "east_cell1"))
    };
    let r = site.graph.resolve(blackout)?;
    if r.get(site.grant_hosp)
        != Some(&AcPower {
            voltage: 230,
            watts: 1000,
        })
        || r.get(site.grant_clinic)
            != Some(&AcPower {
                voltage: 230,
                watts: 600,
            })
        || r.get(site.grant_lab).is_some()
        || r.get(site.grant_dc).is_some()
        || r.get(site.clinic_aux)
            != Some(&ResidualPower {
                voltage: 230,
                watts: 200,
            })
        || r.is_active(site.pierce_cell1)
        || r.is_active(site.auditor_hijack)
        || r.get(site.west_grant_lab)
            != Some(&AcPower {
                voltage: 230,
                watts: 500,
            })
    {
        return Err("unexpected scenario 1 microgrid resolution".into());
    }

    // Passive silent-listener witness check: `site_auditor` observes grants via `scope`
    // (`can_observe == true`) even though target enforcement blocked `auditor_hijack`!
    let witnessed_watts: u32 = [site.grant_hosp, site.grant_clinic, site.west_grant_lab]
        .iter()
        .filter(|&&h| site.graph.can_observe(&"site_auditor", h))
        .filter_map(|&h| r.get(h).map(|p| p.watts))
        .sum();
    if witnessed_watts != 2100 {
        return Err("expected silent auditor to witness 2100 W of active grants".into());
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
    if rd.get(degraded.grant_hosp)
        != Some(&AcPower {
            voltage: 230,
            watts: 800,
        })
        || rd.get(degraded.grant_clinic).is_some()
        || rd.get(degraded.clinic_diesel)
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
        "2/3 cells (1600W): hosp={:?}, clinic={:?}, lab_east={:?}, dc12v={:?}, aux={:?}, lab_west={:?}, auditor_witnessed={}W (hijack_blocked={})",
        r.get(site.grant_hosp),
        r.get(site.grant_clinic),
        r.get(site.grant_lab),
        r.get(site.grant_dc),
        r.get(site.clinic_aux),
        r.get(site.west_grant_lab),
        witnessed_watts,
        !r.is_active(site.auditor_hijack),
    );
    println!(
        "Degraded (800W): prio1_hosp_partial={:?}, strict_clinic_diesel={:?}",
        rd.get(degraded.grant_hosp),
        rd.get(degraded.clinic_diesel),
    );
    println!(
        "Spacetime & Superagent: J^-(clinic_aux)={} nodes (stratum {:?}), bank_east dir={} interior/{} surface",
        cone.len(),
        r.stratum(site.clinic_aux),
        dir.interior_promises.len(),
        dir.surface_promises.len(),
    );
    Ok(())
}
