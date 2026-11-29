//! `Agent::UiConsole` — the GUI itself implemented as an autonomous Baugr agent!
//!
//! Notice how cleanly Promise Theory decouples the UI from the microgrid:
//! 1. Outgoing user requests are constructed as `Agent::UiConsole`'s OWN standalone
//!    `PromiseGraph` (`build_ui_subgraph`) and composed into the world via `world.merge(...)`.
//! 2. Because `UiConsole` only emits `+` offers, it CANNOT coerce any grid agent:
//!    a proposal takes effect iff the target agent voluntarily emits a matching `-`
//!    acceptance promise (`can_depend == true`, Law I-c).
//! 3. Incoming display data passes strictly through `graph.can_observe(&Agent::UiConsole, id)`:
//!    interior promises behind opaque superagents (`BankEast`, `BankWest`) and promises that
//!    omit `UiConsole` from `scope` are genuinely invisible to `UiConsole` at runtime!
//!    Only the explicitly labeled out-of-band `directory_of` X-Ray peeks inside opaque walls.

use std::collections::{BTreeMap, BTreeSet};

use baugr::{
    Diagnostic, LinkKind, NodeKind, Polarity, Promise, PromiseGraph, PromiseId, SstNode,
    directory_of, project_sst,
};

use crate::grid::{
    Agent, PromiseKey, PromiseRegistry, ScenarioScope, UiBankReserve, UiClinicStrict,
    UiShedHospital, WorldConfig, build_grid_subgraph,
};

// ============================================================================
// UI Agent's Outgoing `+` Proposals
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UiProposals {
    pub shed_hospital_600w: bool,
    pub clinic_strict_800w: bool,
    pub bank_east_reserve_3: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProposalStatus {
    /// `UiConsole` is not currently emitting this `+` proposal.
    NotProposed,
    /// `UiConsole` emits `+` targeting the peer, but peer has no matching `-` promise (Law I-c!).
    UnacceptedOffer,
    /// Peer voluntarily promised `-` targeting `UiConsole` (`can_depend == true`).
    BilaterallyBound,
}

/// Builds `Agent::UiConsole`'s standalone subgraph containing ONLY the UI's own `+` proposals.
pub fn build_ui_subgraph(
    scope: ScenarioScope,
    proposals: UiProposals,
    registry: &mut PromiseRegistry,
) -> PromiseGraph<Agent, bool> {
    let mut g = PromiseGraph::new();
    g.add_agent(Agent::UiConsole);

    let has_auditor = matches!(
        scope,
        ScenarioScope::Step07Scope | ScenarioScope::FullMicrogrid
    );
    let has_hospital_ui = matches!(
        scope,
        ScenarioScope::Step03UiAgent | ScenarioScope::FullMicrogrid
    );
    let has_full_site = scope == ScenarioScope::FullMicrogrid;

    if has_hospital_ui && proposals.shed_hospital_600w {
        let h = g.add_promise(
            Promise::fixed(
                Agent::UiConsole,
                Polarity::Plus,
                [Agent::Hospital],
                UiShedHospital { target_watts: 600 },
            )
            .also_visible_to(has_auditor.then_some(Agent::SiteAuditor)),
        );
        registry.register_id(PromiseKey::UiShedHospital, h.id());
        registry.ui_shed = Some(h);
    }

    if has_full_site && proposals.clinic_strict_800w {
        let h = g.add_promise(
            Promise::fixed(
                Agent::UiConsole,
                Polarity::Plus,
                [Agent::Clinic],
                UiClinicStrict,
            )
            .also_visible_to([Agent::SiteAuditor]),
        );
        registry.register_id(PromiseKey::UiClinicStrict, h.id());
        registry.ui_strict = Some(h);
    }

    if has_full_site && proposals.bank_east_reserve_3 {
        let h = g.add_promise(
            Promise::fixed(
                Agent::UiConsole,
                Polarity::Plus,
                [Agent::BankEast],
                UiBankReserve { min_cells: 3 },
            )
            .also_visible_to([Agent::SiteAuditor]),
        );
        registry.register_id(PromiseKey::UiBankReserve, h.id());
        registry.ui_reserve = Some(h);
    }

    g
}

// ============================================================================
// Filtered View Observed by `Agent::UiConsole` (GPUI renders strictly from this!)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConeRelation {
    Selected,
    ReverseCause,
    ForwardEffect,
    Outside,
    NoneSelected,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EpistemicView {
    /// `graph.can_observe(&Agent::UiConsole, id) == true`
    Observed { active: bool, value_badge: String },
    /// Blocked by an opaque superagent wall (`!no_opaque_wall(UiConsole, promiser)`).
    /// `xray_badge` is `Some(...)` ONLY when the out-of-band `directory_of` X-Ray is enabled.
    BehindOpaqueWall {
        wall: Agent,
        xray_active: Option<bool>,
        xray_badge: Option<String>,
    },
    /// Outside `UiConsole`'s visibility scope (`!in_scope(UiConsole, id)`).
    OutOfScope,
}

#[derive(Clone, Debug)]
pub struct PromiseCardView {
    pub key: PromiseKey,
    pub promiser: Agent,
    pub polarity: Polarity,
    pub target: Vec<Agent>,
    pub scope: Vec<Agent>,
    pub stratum: usize,
    pub visibility: EpistemicView,
    pub cone: ConeRelation,
    pub direct_deps: Vec<PromiseKey>,
    pub direct_dependents: Vec<PromiseKey>,
}

#[derive(Clone, Debug)]
pub struct LintEntry {
    pub kind: &'static str,
    pub message: String,
    pub related_key: Option<PromiseKey>,
}

#[derive(Clone, Debug)]
pub struct DirectorySummary {
    pub interior_agents: usize,
    pub interior_promises: usize,
    pub surface_promises: usize,
}

#[derive(Clone, Debug)]
pub struct SstSummary {
    pub things: usize,
    pub events: usize,
    pub concepts: usize,
    pub leads_to_edges: usize,
    pub contains_edges: usize,
    pub expresses_edges: usize,
    pub causal_sources: usize,
    pub causal_sinks: usize,
    pub causal_hubs: usize,
}

#[derive(Clone, Debug)]
pub struct LiveOutcomeMetrics {
    pub alice_offer_watts: u32,
    pub bob_drawn_watts: u32,
    pub hospital_req_watts: u32,
    pub hospital_grant_watts: u32,
    pub hospital_drawn_watts: u32,
    pub clinic_grant_watts: u32,
    pub clinic_drawn_watts: u32,
    pub clinic_aux_watts: u32,
    pub clinic_diesel_watts: u32,
    pub lab_east_watts: u32,
    pub lab_west_watts: u32,
    pub lab_drawn_watts: u32,
    pub factory_drawn_watts: u32,
    pub dc_grant_watts: u32,
    pub pierce_drawn_watts: u32,
    pub hijack_drawn_watts: u32,
    pub auditor_witnessed_watts: u32,
    pub east_mains_sensed_live: bool,
}

#[derive(Clone, Debug)]
pub struct UiSnapshot {
    pub cards: BTreeMap<PromiseKey, PromiseCardView>,
    pub total_promises: usize,
    pub observed_by_ui: usize,
    pub hidden_by_wall: usize,
    pub hidden_by_scope: usize,
    pub shed_status: ProposalStatus,
    pub strict_status: ProposalStatus,
    pub reserve_status: ProposalStatus,
    pub active_ui_bindings: usize,
    pub lint_entries: Vec<LintEntry>,
    pub sst: SstSummary,
    pub east_dir: DirectorySummary,
    pub west_dir: DirectorySummary,
    pub selected: Option<PromiseKey>,
    pub selected_j_minus_count: usize,
    pub selected_j_plus_count: usize,
    pub metrics: LiveOutcomeMetrics,
}

/// Composes the autonomous grid subgraph + `UiConsole`'s standalone subgraph via `merge`,
/// resolves subjective observer-local assessments `α`, projects Semantic Spacetime `γ(3,4)`,
/// and extracts `Agent::UiConsole`'s strictly law-abiding observation snapshot.
///
/// # Errors
/// Returns an error string if graph construction or acyclicity resolution fails.
pub fn evaluate_world(
    cfg: &WorldConfig,
    proposals: UiProposals,
    selected: Option<PromiseKey>,
    xray_enabled: bool,
) -> Result<UiSnapshot, String> {
    // 1. Build autonomous grid + standalone UiConsole subgraph and compose via `merge`.
    let mut grid = build_grid_subgraph(cfg).map_err(|e| format!("grid build error: {e}"))?;
    let ui_sub = build_ui_subgraph(cfg.scope, proposals, &mut grid.registry);
    grid.graph
        .merge(ui_sub)
        .map_err(|e| format!("graph merge error: {e}"))?;

    let graph = grid.graph;
    let reg = grid.registry;

    // 2. Resolve using subjective observer-local assessment `α(observer, promise)`.
    let resolved = graph
        .resolve(|obs, pref| cfg.assess(*obs, pref))
        .map_err(|e| format!("cycle error: {e}"))?;

    // 3. Project canonical Semantic Spacetime γ(3,4) & coarse-graining directories.
    let sst_graph = project_sst(&graph);
    let east_d = directory_of(&graph, &Agent::BankEast);
    let west_d = directory_of(&graph, &Agent::BankWest);

    // 4. Causal light cones J⁻ / J⁺ for the currently selected promise.
    let active_selected = selected.filter(|k| reg.key_to_id.contains_key(k));
    let (j_minus_ids, j_plus_ids): (BTreeSet<PromiseId>, BTreeSet<PromiseId>) = if let Some(sel_key) =
        active_selected
        && let Some(&sel_id) = reg.key_to_id.get(&sel_key)
    {
        let node = SstNode::Promise(sel_id);
        let minus = sst_graph
            .reverse_causal_cone(&node)
            .into_iter()
            .filter_map(|n| match n {
                SstNode::Promise(id) => Some(id),
                _ => None,
            })
            .collect();
        let plus = sst_graph
            .forward_causal_cone(&node)
            .into_iter()
            .filter_map(|n| match n {
                SstNode::Promise(id) => Some(id),
                _ => None,
            })
            .collect();
        (minus, plus)
    } else {
        (BTreeSet::new(), BTreeSet::new())
    };

    // 5. Reverse-index direct dependents for inspector readability.
    let mut deps_map: BTreeMap<PromiseId, Vec<PromiseKey>> = BTreeMap::new();
    let mut dependents_map: BTreeMap<PromiseId, Vec<PromiseKey>> = BTreeMap::new();
    for (&key, &id) in &reg.key_to_id {
        let deps: Vec<PromiseKey> = graph
            .dependencies_of(id)
            .into_iter()
            .filter_map(|d| reg.id_to_key.get(&d).copied())
            .collect();
        for &dep_key in &deps {
            if let Some(&dep_id) = reg.key_to_id.get(&dep_key) {
                dependents_map.entry(dep_id).or_default().push(key);
            }
        }
        deps_map.insert(id, deps);
    }

    // 6. Build strictly filtered `UiConsole` observation cards via `graph.can_observe`.
    let mut cards = BTreeMap::new();
    let mut observed_by_ui = 0usize;
    let mut hidden_by_wall = 0usize;
    let mut hidden_by_scope = 0usize;

    for (&key, &id) in &reg.key_to_id {
        let Some(pref) = graph.promise(id) else {
            continue;
        };
        let promiser = *pref.promiser();
        let can_obs = graph.can_observe(&Agent::UiConsole, id);

        let visibility = if can_obs {
            observed_by_ui = observed_by_ui.saturating_add(1);
            if let Some(badge) = reg.format_resolved(key, &resolved) {
                EpistemicView::Observed {
                    active: true,
                    value_badge: badge,
                }
            } else {
                EpistemicView::Observed {
                    active: false,
                    value_badge: inactive_label(key, cfg),
                }
            }
        } else if !graph.no_opaque_wall(&Agent::UiConsole, &promiser) {
            hidden_by_wall = hidden_by_wall.saturating_add(1);
            let wall = graph
                .chamber_of(&promiser)
                .copied()
                .unwrap_or(Agent::BankEast);
            let (xray_active, xray_badge) = if xray_enabled {
                match reg.format_resolved(key, &resolved) {
                    Some(b) => (Some(true), Some(b)),
                    None => (Some(false), Some(inactive_label(key, cfg))),
                }
            } else {
                (None, None)
            };
            EpistemicView::BehindOpaqueWall {
                wall,
                xray_active,
                xray_badge,
            }
        } else {
            hidden_by_scope = hidden_by_scope.saturating_add(1);
            EpistemicView::OutOfScope
        };

        let cone = match active_selected {
            None => ConeRelation::NoneSelected,
            Some(sel) if sel == key => ConeRelation::Selected,
            Some(_) if j_minus_ids.contains(&id) => ConeRelation::ReverseCause,
            Some(_) if j_plus_ids.contains(&id) => ConeRelation::ForwardEffect,
            Some(_) => ConeRelation::Outside,
        };

        cards.insert(
            key,
            PromiseCardView {
                key,
                promiser,
                polarity: pref.polarity(),
                target: pref.target().iter().copied().collect(),
                scope: pref.scope().iter().copied().collect(),
                stratum: resolved.stratum(id).unwrap_or(0),
                visibility,
                cone,
                direct_deps: deps_map.remove(&id).unwrap_or_default(),
                direct_dependents: dependents_map.remove(&id).unwrap_or_default(),
            },
        );
    }

    // 7. Evaluate bilateral binding status for each of `UiConsole`'s 3 proposals!
    let shed_status = proposal_status(
        &graph,
        &reg,
        proposals.shed_hospital_600w,
        PromiseKey::UiShedHospital,
        PromiseKey::HospitalAcceptUi,
    );
    let strict_status = proposal_status(
        &graph,
        &reg,
        proposals.clinic_strict_800w,
        PromiseKey::UiClinicStrict,
        PromiseKey::ClinicAcceptUi,
    );
    let reserve_status = proposal_status(
        &graph,
        &reg,
        proposals.bank_east_reserve_3,
        PromiseKey::UiBankReserve,
        PromiseKey::EastAcceptUi,
    );
    let active_ui_bindings = [shed_status, strict_status, reserve_status]
        .into_iter()
        .filter(|&s| s == ProposalStatus::BilaterallyBound)
        .count();

    // 8. Run `graph.lint()` diagnostics.
    let lint_entries = graph
        .lint()
        .into_iter()
        .map(|d| format_diagnostic(&d, &reg))
        .collect();

    // 9. Extract SST γ(3,4) metrics.
    let mut things = 0usize;
    let mut events = 0usize;
    let mut concepts = 0usize;
    for &kind in sst_graph.nodes().values() {
        match kind {
            NodeKind::Thing => things = things.saturating_add(1),
            NodeKind::Event => events = events.saturating_add(1),
            NodeKind::Concept => concepts = concepts.saturating_add(1),
        }
    }
    let sst = SstSummary {
        things,
        events,
        concepts,
        leads_to_edges: sst_graph.axis_edges(LinkKind::LeadsTo).len(),
        contains_edges: sst_graph.axis_edges(LinkKind::Contains).len(),
        expresses_edges: sst_graph.axis_edges(LinkKind::Expresses).len(),
        causal_sources: sst_graph.sources(LinkKind::LeadsTo).len(),
        causal_sinks: sst_graph.sinks(LinkKind::LeadsTo).len(),
        causal_hubs: sst_graph.appointed_hubs(LinkKind::LeadsTo).len(),
    };

    // 10. Ground-truth tutorial metrics (used strictly for tutorial checklist & auditor KPIs).
    let auditor_witnessed_watts: u32 = [
        PromiseKey::EastGrantHospital,
        PromiseKey::EastGrantClinic,
        PromiseKey::EastGrantLab,
        PromiseKey::EastGrantDc,
        PromiseKey::WestGrantLab,
    ]
    .into_iter()
    .filter_map(|k| {
        let id = reg.key_to_id.get(&k).copied()?;
        graph
            .can_observe(&Agent::SiteAuditor, id)
            .then(|| reg.ac_watts(k, &resolved))
    })
    .sum();

    let hospital_req_watts = reg
        .req
        .get(&PromiseKey::HospitalReq)
        .and_then(|&h| resolved.get(h))
        .map_or(0, |r| r.watts);
    let east_mains_sensed_live = reg
        .sense
        .get(&PromiseKey::EastSenseMains)
        .is_some_and(|h| resolved.is_active(*h));

    let metrics = LiveOutcomeMetrics {
        alice_offer_watts: reg.ac_watts(PromiseKey::AliceOffer, &resolved),
        bob_drawn_watts: reg.drawn_watts(PromiseKey::BobAccept, &resolved),
        hospital_req_watts,
        hospital_grant_watts: reg.ac_watts(PromiseKey::EastGrantHospital, &resolved),
        hospital_drawn_watts: reg.drawn_watts(PromiseKey::HospitalDraw, &resolved),
        clinic_grant_watts: reg.ac_watts(PromiseKey::EastGrantClinic, &resolved),
        clinic_drawn_watts: reg.drawn_watts(PromiseKey::ClinicDraw, &resolved),
        clinic_aux_watts: reg.residual_watts(PromiseKey::ClinicAux, &resolved),
        clinic_diesel_watts: reg.diesel_watts(PromiseKey::ClinicDiesel, &resolved),
        lab_east_watts: reg.ac_watts(PromiseKey::EastGrantLab, &resolved),
        lab_west_watts: reg.ac_watts(PromiseKey::WestGrantLab, &resolved),
        lab_drawn_watts: reg.drawn_watts(PromiseKey::LabDraw, &resolved),
        factory_drawn_watts: reg.drawn_watts(PromiseKey::FactoryDraw, &resolved),
        dc_grant_watts: reg.ac_watts(PromiseKey::EastGrantDc, &resolved),
        pierce_drawn_watts: reg.drawn_watts(PromiseKey::HospitalPierceCell1, &resolved),
        hijack_drawn_watts: reg.drawn_watts(PromiseKey::AuditorHijack, &resolved),
        auditor_witnessed_watts,
        east_mains_sensed_live,
    };

    Ok(UiSnapshot {
        total_promises: cards.len(),
        cards,
        observed_by_ui,
        hidden_by_wall,
        hidden_by_scope,
        shed_status,
        strict_status,
        reserve_status,
        active_ui_bindings,
        lint_entries,
        sst,
        east_dir: DirectorySummary {
            interior_agents: east_d.interior_agents.len(),
            interior_promises: east_d.interior_promises.len(),
            surface_promises: east_d.surface_promises.len(),
        },
        west_dir: DirectorySummary {
            interior_agents: west_d.interior_agents.len(),
            interior_promises: west_d.interior_promises.len(),
            surface_promises: west_d.surface_promises.len(),
        },
        selected: active_selected,
        selected_j_minus_count: j_minus_ids.len().saturating_sub(1),
        selected_j_plus_count: j_plus_ids.len().saturating_sub(1),
        metrics,
    })
}

fn proposal_status(
    graph: &PromiseGraph<Agent, bool>,
    reg: &PromiseRegistry,
    proposed: bool,
    ui_key: PromiseKey,
    accept_key: PromiseKey,
) -> ProposalStatus {
    if !proposed {
        return ProposalStatus::NotProposed;
    }
    let Some(&ui_id) = reg.key_to_id.get(&ui_key) else {
        return ProposalStatus::NotProposed;
    };
    if let Some(&acc_id) = reg.key_to_id.get(&accept_key)
        && graph.can_depend(acc_id, ui_id)
    {
        return ProposalStatus::BilaterallyBound;
    }
    ProposalStatus::UnacceptedOffer
}

fn inactive_label(key: PromiseKey, cfg: &WorldConfig) -> String {
    match key {
        PromiseKey::EastSenseMains | PromiseKey::WestSenseMains => String::from("MAINS OUT"),
        PromiseKey::HospitalPierceCell1 => {
            if cfg.bank_east_opaque {
                String::from("BLOCKED BY WALL")
            } else {
                String::from("INACTIVE (0W)")
            }
        }
        PromiseKey::AuditorHijack => String::from("BLOCKED (NOT TARGET)"),
        PromiseKey::EastGrantDc => String::from("IGNORED (12V != 230V)"),
        PromiseKey::ClinicDiesel => String::from("STANDBY"),
        PromiseKey::ClinicAux => String::from("NO DEFICIT (0W)"),
        PromiseKey::HospitalAcceptUi | PromiseKey::ClinicAcceptUi | PromiseKey::EastAcceptUi => {
            String::from("LISTENING (IDLE)")
        }
        PromiseKey::FactoryDraw => String::from("NO MAINS (0W)"),
        _ => String::from("INACTIVE (0W)"),
    }
}

fn format_diagnostic(d: &Diagnostic<Agent, PromiseId>, reg: &PromiseRegistry) -> LintEntry {
    let pname = |id: &PromiseId| {
        reg.id_to_key
            .get(id)
            .copied()
            .map_or("unknown", PromiseKey::short_name)
    };
    match d {
        Diagnostic::UnknownAgent { promise, agent } => LintEntry {
            kind: "UnknownAgent",
            message: format!(
                "{} references unregistered agent {}",
                pname(promise),
                agent.label()
            ),
            related_key: reg.id_to_key.get(promise).copied(),
        },
        Diagnostic::TargetOutsideScope { promise, target } => LintEntry {
            kind: "TargetOutsideScope",
            message: format!(
                "{} targets {} outside its own scope",
                pname(promise),
                target.label()
            ),
            related_key: reg.id_to_key.get(promise).copied(),
        },
        Diagnostic::TargetBehindOpaqueWall { promise, target } => LintEntry {
            kind: "TargetBehindOpaqueWall",
            message: format!(
                "{} targets {} across an opaque superagent wall",
                pname(promise),
                target.label()
            ),
            related_key: reg.id_to_key.get(promise).copied(),
        },
        Diagnostic::IncompleteInformation {
            promise,
            dependency,
            blind_target,
        } => LintEntry {
            kind: "IncompleteInformation",
            message: format!(
                "{} depends on own {} which target {} cannot observe (Burgess Def. L475)",
                pname(promise),
                pname(dependency),
                blind_target.label()
            ),
            related_key: reg.id_to_key.get(promise).copied(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(cond: bool, msg: &str) -> Result<(), String> {
        if cond { Ok(()) } else { Err(String::from(msg)) }
    }

    #[test]
    fn default_world_has_zero_lint_diagnostics_and_hides_opaque_cells_from_ui() -> Result<(), String>
    {
        let cfg = WorldConfig::default();
        let props = UiProposals::default();
        let snap = evaluate_world(&cfg, props, None, false)?;

        check(snap.lint_entries.is_empty(), "expected 0 lint diagnostics")?;
        check(snap.hidden_by_wall == 4, "expected 4 hidden opaque cells")?;
        check(
            snap.hidden_by_scope == 0,
            "expected 0 out-of-scope promises",
        )?;
        check(
            snap.metrics.hospital_grant_watts == 1000,
            "hospital grant 1000W",
        )?;
        check(snap.metrics.clinic_grant_watts == 600, "clinic grant 600W")?;
        check(snap.metrics.clinic_aux_watts == 200, "clinic aux 200W")?;
        check(snap.metrics.lab_west_watts == 500, "lab west 500W")?;
        check(snap.metrics.factory_drawn_watts == 1500, "factory 1500W")?;
        check(
            snap.metrics.auditor_witnessed_watts == 2100,
            "auditor witnessed 2100W",
        )?;
        Ok(())
    }

    #[test]
    fn law_1c_unaccepted_ui_proposal_is_causally_inert_until_voluntarily_accepted()
    -> Result<(), String> {
        let mut cfg = WorldConfig {
            hospital_accepts_ui: false,
            ..WorldConfig::default()
        };
        let props = UiProposals {
            shed_hospital_600w: true,
            ..UiProposals::default()
        };

        let ignored = evaluate_world(&cfg, props, None, false)?;
        check(
            ignored.shed_status == ProposalStatus::UnacceptedOffer,
            "expected UnacceptedOffer",
        )?;
        check(
            ignored.metrics.hospital_req_watts == 1000,
            "req stays 1000W",
        )?;
        check(
            ignored.metrics.clinic_grant_watts == 600,
            "clinic stays 600W",
        )?;
        check(ignored.metrics.clinic_aux_watts == 200, "aux stays 200W")?;

        cfg.hospital_accepts_ui = true;
        let bound = evaluate_world(&cfg, props, None, false)?;
        check(
            bound.shed_status == ProposalStatus::BilaterallyBound,
            "expected BilaterallyBound",
        )?;
        check(bound.lint_entries.is_empty(), "expected 0 lint entries")?;
        check(bound.metrics.hospital_req_watts == 600, "req drops to 600W")?;
        check(bound.metrics.hospital_grant_watts == 600, "grant 600W")?;
        check(
            bound.metrics.clinic_grant_watts == 800,
            "clinic rises to 800W",
        )?;
        check(bound.metrics.clinic_aux_watts == 0, "aux drops to 0W")?;
        check(bound.metrics.lab_east_watts == 200, "lab east gets 200W")?;
        Ok(())
    }

    #[test]
    fn law_2_opaque_wall_blocks_both_ui_visibility_and_hospital_piercing() -> Result<(), String> {
        let mut cfg = WorldConfig {
            east_cell1_ok: true,
            enable_pierce_cell1: true,
            bank_east_opaque: true,
            ..WorldConfig::default()
        };
        let props = UiProposals::default();

        let opaque = evaluate_world(&cfg, props, None, false)?;
        check(opaque.metrics.pierce_drawn_watts == 0, "pierce blocked")?;
        check(
            opaque
                .lint_entries
                .iter()
                .any(|l| l.kind == "TargetBehindOpaqueWall"),
            "lint reports TargetBehindOpaqueWall",
        )?;
        check(
            matches!(
                opaque
                    .cards
                    .get(&PromiseKey::EastCell1Power)
                    .map(|c| &c.visibility),
                Some(EpistemicView::BehindOpaqueWall {
                    wall: Agent::BankEast,
                    ..
                })
            ),
            "EastCell1 hidden behind BankEast wall",
        )?;

        cfg.bank_east_opaque = false;
        let trans = evaluate_world(&cfg, props, None, false)?;
        check(
            trans.metrics.pierce_drawn_watts == 500,
            "pierce succeeds 500W",
        )?;
        check(
            trans.lint_entries.is_empty(),
            "0 lint warnings when transparent",
        )?;
        check(
            matches!(
                trans
                    .cards
                    .get(&PromiseKey::EastCell1Power)
                    .map(|c| &c.visibility),
                Some(EpistemicView::Observed { active: true, .. })
            ),
            "EastCell1 observed when transparent",
        )?;
        Ok(())
    }

    #[test]
    fn law_1d_and_scope_decoupling_block_hijack_and_blind_ui_without_hurting_grid()
    -> Result<(), String> {
        let cfg = WorldConfig {
            enable_auditor_hijack: true,
            ui_in_bank_east_scope: false,
            ..WorldConfig::default()
        };
        let props = UiProposals::default();
        let snap = evaluate_world(&cfg, props, None, false)?;

        check(snap.metrics.hijack_drawn_watts == 0, "hijack blocked")?;
        check(snap.hidden_by_scope >= 6, "UI blinded to BankEast surface")?;
        check(
            snap.metrics.hospital_grant_watts == 1000,
            "hospital unaffected",
        )?;
        check(snap.metrics.clinic_grant_watts == 600, "clinic unaffected")?;
        Ok(())
    }

    #[test]
    fn complete_information_bug_triggers_lint_diagnostic() -> Result<(), String> {
        let cfg = WorldConfig {
            inject_complete_info_bug: true,
            ..WorldConfig::default()
        };
        let snap = evaluate_world(&cfg, UiProposals::default(), None, false)?;
        check(
            snap.lint_entries
                .iter()
                .any(|l| l.kind == "IncompleteInformation"),
            "lint reports IncompleteInformation",
        )?;
        Ok(())
    }

    #[test]
    fn degraded_800w_partial_p1_and_strict_clinic_diesel_failover() -> Result<(), String> {
        let cfg = WorldConfig {
            east_cell1_ok: false,
            east_cell2_ok: true,
            east_cell3_ok: true,
            east_cell_watts: 400,
            clinic_accepts_ui: true,
            ..WorldConfig::default()
        };
        let props = UiProposals {
            clinic_strict_800w: true,
            ..UiProposals::default()
        };
        let snap = evaluate_world(&cfg, props, None, false)?;
        check(
            snap.strict_status == ProposalStatus::BilaterallyBound,
            "clinic bound to strict UI proposal",
        )?;
        check(
            snap.metrics.hospital_grant_watts == 800,
            "priority 1 gets partial 800W grant",
        )?;
        check(snap.metrics.clinic_grant_watts == 0, "clinic grant 0W")?;
        check(
            snap.metrics.clinic_diesel_watts == 800,
            "clinic diesel 800W",
        )?;
        check(snap.metrics.dc_grant_watts == 0, "12V sensor ignored")?;
        check(snap.metrics.lab_west_watts == 500, "lab falls back to west")?;
        Ok(())
    }

    #[test]
    fn law_3_causal_cone_invariance_under_outside_perturbations() -> Result<(), String> {
        let base_cfg = WorldConfig::default();
        let base = evaluate_world(
            &base_cfg,
            UiProposals::default(),
            Some(PromiseKey::ClinicAux),
            true,
        )?;

        // Verify WestCell1 and FactoryDraw lie strictly outside ClinicAux's J⁻ cone.
        check(
            base.cards
                .get(&PromiseKey::WestCell1Power)
                .is_some_and(|c| c.cone == ConeRelation::Outside),
            "WestCell1 outside ClinicAux cone",
        )?;
        check(
            base.cards
                .get(&PromiseKey::FactoryDraw)
                .is_some_and(|c| c.cone == ConeRelation::Outside),
            "FactoryDraw outside ClinicAux cone",
        )?;

        // Perturb both outside-cone assessments; ClinicAux MUST remain 100% invariant!
        let perturbed_cfg = WorldConfig {
            west_cell1_ok: false,
            factory_feeder_mains_up: false,
            ..base_cfg
        };
        let perturbed = evaluate_world(
            &perturbed_cfg,
            UiProposals::default(),
            Some(PromiseKey::ClinicAux),
            true,
        )?;
        check(
            perturbed.metrics.clinic_aux_watts == base.metrics.clinic_aux_watts,
            "ClinicAux invariant to outside-cone perturbations",
        )?;
        check(
            perturbed.metrics.factory_drawn_watts == 0 && perturbed.metrics.lab_west_watts == 0,
            "outside-cone agents actually changed",
        )?;
        // Law IV: every dependency sits strictly in a lower topological stratum (`rank(d) < rank(p)`).
        for card in base.cards.values() {
            for dep in &card.direct_deps {
                let dep_stratum = base.cards.get(dep).map_or(usize::MAX, |c| c.stratum);
                check(
                    dep_stratum < card.stratum,
                    "stratum strictly increases along dependencies",
                )?;
            }
        }
        Ok(())
    }
}
