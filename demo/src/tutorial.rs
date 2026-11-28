//! Guided 8-chapter philosophical & practical interactive tutorial for `baugr` v0.8.0.

use crate::grid::{PromiseKey, WorldConfig};
use crate::ui_agent::{ProposalStatus, UiProposals, UiSnapshot};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ChapterId {
    AutonomyAndUiAgent,
    ConditionalLawAndLint,
    SubjectiveAssessments,
    EmergentAllocation,
    OpaqueHorizons,
    TargetVsScope,
    CausalLightCones,
    FreeSandbox,
}

impl ChapterId {
    pub const ALL: [Self; 8] = [
        Self::AutonomyAndUiAgent,
        Self::ConditionalLawAndLint,
        Self::SubjectiveAssessments,
        Self::EmergentAllocation,
        Self::OpaqueHorizons,
        Self::TargetVsScope,
        Self::CausalLightCones,
        Self::FreeSandbox,
    ];

    #[must_use]
    pub const fn number(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => "01",
            Self::ConditionalLawAndLint => "02",
            Self::SubjectiveAssessments => "03",
            Self::EmergentAllocation => "04",
            Self::OpaqueHorizons => "05",
            Self::TargetVsScope => "06",
            Self::CausalLightCones => "07",
            Self::FreeSandbox => "08",
        }
    }

    #[must_use]
    pub const fn short_title(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => "Autonomy & UI Agent",
            Self::ConditionalLawAndLint => "Conditional Law + Lint",
            Self::SubjectiveAssessments => "Subjective Reality (α)",
            Self::EmergentAllocation => "Priority & Failover",
            Self::OpaqueHorizons => "Opaque Event Horizons",
            Self::TargetVsScope => "Target vs. Scope",
            Self::CausalLightCones => "Spacetime Cones J⁻/J⁺",
            Self::FreeSandbox => "Free Sandbox",
        }
    }

    #[must_use]
    pub const fn headline(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => "No Agent Can Coerce Another — Even This UI!",
            Self::ConditionalLawAndLint => {
                "Conditional Promise Law (+b | -c) & Complete Information"
            }
            Self::SubjectiveAssessments => "There Is No Single Global Truth: α(observer, p)",
            Self::EmergentAllocation => "Emergent Supply, Partial Grants & Autonomous Failover",
            Self::OpaqueHorizons => "Opaque Superagents & Non-Piercing Boundaries",
            Self::TargetVsScope => "Silent Witnesses (scope \\ target) & Decoupled UI",
            Self::CausalLightCones => "Semantic Spacetime γ(3,4) & Causal Light Cones",
            Self::FreeSandbox => "Free Interactive Microgrid Sandbox",
        }
    }

    #[must_use]
    pub const fn formal_law(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => {
                "Law I-c · autonomy_unaccepted_offer_inert (Bilateral + / - required)"
            }
            Self::ConditionalLawAndLint => {
                "Burgess Def. L475 · +b | -c & graph.lint() CompleteInformation"
            }
            Self::SubjectiveAssessments => {
                "Observer-Local α(obs, p) -> V · No omniscient global state"
            }
            Self::EmergentAllocation => {
                "Burgess Lemma L1975 · inBoundary emergence + wanted.min(remaining)"
            }
            Self::OpaqueHorizons => {
                "Law II · boundary_firewall_invariance & TargetBehindOpaqueWall"
            }
            Self::TargetVsScope => "Law I-d · autonomy_untargeted_imposition_inert & can_observe",
            Self::CausalLightCones => {
                "Law III · causal_cone_invariance · Φ : PromiseGraph -> γ(3,4)"
            }
            Self::FreeSandbox => "All Baugr v0.8.0 laws active live · 0 cycles · snapshot-pure",
        }
    }

    #[must_use]
    pub const fn philosophy(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => {
                "In Promise Theory, every entity is autonomous: an agent can ONLY promise its own behavior (+ offer or - acceptance). Traditional dashboards cheat by mutating services directly (coercion). Here, this GPUI window is itself Agent::UiConsole — merged into the exact same PromiseGraph. Its buttons only emit `+` proposals!"
            }
            Self::ConditionalLawAndLint => {
                "An agent cannot magically depend on the world without declaring its own `-` acceptance promise first (+b | -c). Bank East declares `-sense_mains` and `-recv_reqs` once, then conditions its `+grant_*` offers on them. Burgess Complete Information requires every recipient of `+grant` to be able to observe those internal premises."
            }
            Self::SubjectiveAssessments => {
                "Promises are declarations of intent; reality is always judged locally by each observer via α(observer, promise). Two agents observing the exact same `+Mains(5000W)` promise can reach opposite assessments simultaneously — e.g., when only the hospital feeder breaker trips while the factory feeder stays live."
            }
            Self::EmergentAllocation => {
                "Bank East is a superagent whose 230V AC supply emerges dynamically from healthy interior 48V DC cells. Under degradation, Baugr does not need a central scheduler: Bank East allocates `wanted.min(remaining)` across priority-sorted compatible requests (ignoring 12V sensors!), while loads independently draw residual Aux or fire local Diesel."
            }
            Self::OpaqueHorizons => {
                "Superagents hide implementation complexity behind an opaque event horizon (`set_opaque`). No external agent can observe or bind across the wall. Notice this applies to UiConsole itself: EastCell1..3 are genuinely blind to the UI unless you open the out-of-band `directory_of` X-Ray or break the wall by making Bank East transparent."
            }
            Self::TargetVsScope => {
                "Target is WHO may act on a promise; Scope is WHO may observe it. Silent witnesses (SiteAuditor and UiConsole) sit in `scope \\ target`: they can observe grants (`can_observe == true`) without gaining permission to bind or draw power. And removing UiConsole from Bank East's scope blinds the UI without affecting the hospital at all!"
            }
            Self::CausalLightCones => {
                "The functor `project_sst` maps a PromiseGraph into Mark Burgess's Semantic Spacetime γ(3,4) (Things, Events, Concepts; +LeadsTo, +Contains, +Expresses). Clicking any promise reveals its exact Reverse Causal Light Cone J⁻ (causes) and Forward Blast Radius J⁺ (effects). Anything outside J⁻ is mathematically proven unable to affect it."
            }
            Self::FreeSandbox => {
                "Experiment freely! Every click rebuilds a pure snapshot PromiseGraph, merges UiConsole's subgraph, runs bilateral dependency resolution + `lint()` + `project_sst()`, and filters every display card through `can_observe(UiConsole, p)`. Click any promise chip to trace its J⁻ / J⁺ light cone."
            }
        }
    }

    #[must_use]
    pub const fn in_practice(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => {
                "`world.merge(ui_agent::build_ui_subgraph(&proposals))` — Hospital's `+req_bank_east` even tries to observe `UiShedHospital` directly, yet Baugr's kernel blocks `+`/`+` binding until Hospital emits `-accept_ui_shed`."
            }
            Self::ConditionalLawAndLint => {
                "Notice `EastSenseMains` includes Hospital, Clinic, Lab, and DcSensor in `.with_scope(...)`. Removing Hospital immediately triggers `Diagnostic::IncompleteInformation` in `graph.lint()`."
            }
            Self::SubjectiveAssessments => {
                "`graph.resolve(|obs, p| cfg.assess(obs, p))` evaluates α per `(observer, promise)` pair — Factory draws 1500W from Mains while Bank East switches to battery backup in the exact same resolution pass."
            }
            Self::EmergentAllocation => {
                "Each promise is an independent Rust type (`DcPower`, `AcPower`, `PowerRequest`, `ResidualPower`, `LocalDiesel`) — zero monolithic `PromiseKind` enum!"
            }
            Self::OpaqueHorizons => {
                "`graph.can_observe(&Agent::UiConsole, cell)` returns `false` while `BankEast` is opaque; `directory_of(&graph, &Agent::BankEast)` provides formal coarse-graining introspection."
            }
            Self::TargetVsScope => {
                "`EastGrant*` sets `target = {recipient}` and `.with_scope({recipient, SiteAuditor, UiConsole})`. `AuditorHijack` is stripped by `can_depend` even though `can_observe` is true."
            }
            Self::CausalLightCones => {
                "`sst.reverse_causal_cone(&SstNode::Promise(id))` computes exact J⁻; `forward_causal_cone` computes J⁺. Perturbing WestCell1 or Factory leaves `clinic_aux` 100% invariant."
            }
            Self::FreeSandbox => {
                "Try combining UI proposals, consent toggles, feeder faults, cell degradation, opaque walls, and scope decoupling simultaneously!"
            }
        }
    }

    /// Returns `(WorldConfig, UiProposals, initial_selected_promise, initial_xray)`.
    #[must_use]
    pub fn preset(self) -> (WorldConfig, UiProposals, Option<PromiseKey>, bool) {
        match self {
            Self::AutonomyAndUiAgent => (
                WorldConfig {
                    hospital_accepts_ui: false,
                    ..WorldConfig::default()
                },
                UiProposals {
                    shed_hospital_600w: true,
                    clinic_strict_800w: false,
                    bank_east_reserve_3: false,
                },
                Some(PromiseKey::UiShedHospital),
                false,
            ),
            Self::ConditionalLawAndLint => (
                WorldConfig::default(),
                UiProposals::default(),
                Some(PromiseKey::EastGrantHospital),
                false,
            ),
            Self::SubjectiveAssessments => (
                WorldConfig {
                    hospital_feeder_mains_up: false,
                    factory_feeder_mains_up: true,
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::MainsSupply),
                false,
            ),
            Self::EmergentAllocation => (
                WorldConfig {
                    east_cell1_ok: false,
                    east_cell2_ok: true,
                    east_cell3_ok: true,
                    east_cell_watts: 400,
                    clinic_accepts_ui: true,
                    ..WorldConfig::default()
                },
                UiProposals {
                    shed_hospital_600w: false,
                    clinic_strict_800w: true,
                    bank_east_reserve_3: false,
                },
                Some(PromiseKey::ClinicDiesel),
                true,
            ),
            Self::OpaqueHorizons => (
                WorldConfig {
                    east_cell1_ok: true,
                    east_cell2_ok: true,
                    east_cell3_ok: true,
                    bank_east_opaque: true,
                    enable_pierce_cell1: true,
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::HospitalPierceCell1),
                false,
            ),
            Self::TargetVsScope => (
                WorldConfig {
                    enable_auditor_hijack: true,
                    ui_in_bank_east_scope: true,
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::AuditorHijack),
                false,
            ),
            Self::CausalLightCones => (
                WorldConfig::default(),
                UiProposals::default(),
                Some(PromiseKey::ClinicAux),
                true,
            ),
            Self::FreeSandbox => (
                WorldConfig::default(),
                UiProposals::default(),
                Some(PromiseKey::EastGrantClinic),
                true,
            ),
        }
    }

    /// Computes live dynamic feedback reacting to the user's current toggles!
    #[must_use]
    pub fn live_insight(self, cfg: &WorldConfig, snap: &UiSnapshot) -> (bool, String) {
        match self {
            Self::AutonomyAndUiAgent => match snap.shed_status {
                ProposalStatus::UnacceptedOffer => (
                    false,
                    format!(
                        "UiConsole is proposing `+shed_hospital(600W)`, yet Hospital still demands {}W! Why? Hospital has no `-` promise targeting UiConsole (Law I-c). Toggle `Hospital accepts UI (-)` on the right!",
                        snap.metrics.hospital_req_watts
                    ),
                ),
                ProposalStatus::BilaterallyBound => (
                    true,
                    format!(
                        "Bilateral binding active! Hospital voluntarily shed to {}W → Bank East raised Clinic to {}W (Aux dropped to {}W) and offered Lab {}W!",
                        snap.metrics.hospital_req_watts,
                        snap.metrics.clinic_grant_watts,
                        snap.metrics.clinic_aux_watts,
                        snap.metrics.lab_east_watts
                    ),
                ),
                ProposalStatus::NotProposed => (
                    false,
                    String::from(
                        "UiConsole is not currently emitting `+shed_hospital`. Enable the UI proposal on the right to test Law I-c!",
                    ),
                ),
            },
            Self::ConditionalLawAndLint => {
                if cfg.inject_complete_info_bug {
                    (
                        true,
                        format!(
                            "Caught by `graph.lint()`! {} diagnostic(s): Bank East's `grant_hospital` depends on own `-sense_mains`, which Hospital can no longer observe (IncompleteInformation).",
                            snap.lint_entries.len()
                        ),
                    )
                } else {
                    (
                        false,
                        String::from(
                            "Complete Information holds (`0` lint diagnostics). Click `Inject Complete-Info Bug` on the right to hide `-sense_mains` from Hospital and watch `lint()` fire!",
                        ),
                    )
                }
            }
            Self::SubjectiveAssessments => {
                if cfg.hospital_feeder_mains_up == cfg.factory_feeder_mains_up {
                    (
                        false,
                        format!(
                            "Both feeders currently agree (`mains={}`). Flip ONLY one feeder switch on the right to observe divergent local realities!",
                            if cfg.hospital_feeder_mains_up {
                                "UP"
                            } else {
                                "DOWN"
                            }
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Split-brain subjectivity live! From the exact same `+ac_mains(5000W)` promise, Bank East senses mains={}, while Factory draws {}W!",
                            if snap.metrics.east_mains_sensed_live {
                                "LIVE"
                            } else {
                                "DOWN"
                            },
                            snap.metrics.factory_drawn_watts
                        ),
                    )
                }
            }
            Self::EmergentAllocation => {
                if snap.metrics.clinic_diesel_watts > 0 && snap.metrics.hospital_grant_watts < 1000
                {
                    (
                        true,
                        format!(
                            "Severe 800W degradation! Priority-1 Hospital gets a partial {}W offer, 12V sensor is ignored ({}W), strict Clinic fires {}W Diesel, and Lab fails over to Bank West ({}W)!",
                            snap.metrics.hospital_grant_watts,
                            snap.metrics.dc_grant_watts,
                            snap.metrics.clinic_diesel_watts,
                            snap.metrics.lab_west_watts
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Grid adapted automatically: Hospital draws {}W, Clinic primary={}W + Aux={}W + Diesel={}W, Lab draws {}W.",
                            snap.metrics.hospital_drawn_watts,
                            snap.metrics.clinic_drawn_watts,
                            snap.metrics.clinic_aux_watts,
                            snap.metrics.clinic_diesel_watts,
                            snap.metrics.lab_drawn_watts
                        ),
                    )
                }
            }
            Self::OpaqueHorizons => {
                if cfg.bank_east_opaque {
                    (
                        false,
                        format!(
                            "Opaque wall holding! `UiConsole` cannot see EastCell1..3 (`{} hidden by walls`), and Hospital's `pierce_cell1` is BLOCKED ({}W) + caught by `lint()`. Flip Bank East to Transparent to see what happens when the wall falls!",
                            snap.hidden_by_wall, snap.metrics.pierce_drawn_watts
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Opaque wall breached! `UiConsole` suddenly sees EastCell1..3 directly AND Hospital's `pierce_cell1` punches through to draw {}W at 48V, bypassing Bank East's inverter!",
                            snap.metrics.pierce_drawn_watts
                        ),
                    )
                }
            }
            Self::TargetVsScope => {
                if cfg.ui_in_bank_east_scope {
                    (
                        false,
                        format!(
                            "SiteAuditor passively witnesses {}W via `scope`, while `auditor_hijack` is BLOCKED ({}W) because SiteAuditor ∉ target. Now try toggling `UiConsole in Bank East scope` OFF!",
                            snap.metrics.auditor_witnessed_watts, snap.metrics.hijack_drawn_watts
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "UI decoupled! Bank East dropped `UiConsole` from its scope ({} promises now OUT OF SCOPE in the canvas), yet Hospital still gets {}W & SiteAuditor witnesses {}W (hijack={}W)!",
                            snap.hidden_by_scope,
                            snap.metrics.hospital_grant_watts,
                            snap.metrics.auditor_witnessed_watts,
                            snap.metrics.hijack_drawn_watts
                        ),
                    )
                }
            }
            Self::CausalLightCones => {
                let sel = snap.selected.map_or("none", PromiseKey::short_name);
                (
                    snap.selected.is_some(),
                    format!(
                        "Inspecting `{sel}`: {} causes in J⁻ (amber) and {} effects in J⁺ (violet). Dimmed promises lie outside the cone — toggle WestCell1 or Factory Mains and watch `{sel}` stay 100% invariant!",
                        snap.selected_j_minus_count, snap.selected_j_plus_count
                    ),
                )
            }
            Self::FreeSandbox => (
                snap.lint_entries.is_empty(),
                format!(
                    "UiConsole observes {}/{} promises ({} behind opaque walls, {} out of scope) with {} active bilateral UI bindings and {} lint diagnostics.",
                    snap.observed_by_ui,
                    snap.total_promises,
                    snap.hidden_by_wall,
                    snap.hidden_by_scope,
                    snap.active_ui_bindings,
                    snap.lint_entries.len()
                ),
            ),
        }
    }

    /// Interactive mini-experiments with live completion state.
    #[must_use]
    pub fn checklist(
        self,
        cfg: &WorldConfig,
        proposals: UiProposals,
        snap: &UiSnapshot,
    ) -> Vec<(bool, &'static str)> {
        match self {
            Self::AutonomyAndUiAgent => vec![
                (
                    proposals.shed_hospital_600w,
                    "UiConsole emits `+shed_hospital(600W)`",
                ),
                (
                    snap.shed_status == ProposalStatus::BilaterallyBound,
                    "Enable `Hospital accepts UI (-)` to bind",
                ),
                (
                    snap.metrics.clinic_aux_watts == 0 && proposals.shed_hospital_600w,
                    "Watch Clinic hit 800W and Aux drop to 0W",
                ),
            ],
            Self::ConditionalLawAndLint => vec![
                (
                    snap.selected == Some(PromiseKey::EastGrantHospital),
                    "Inspect `grant_hospital` J⁻ causes (`-sense_mains`, `-recv_reqs`)",
                ),
                (
                    cfg.inject_complete_info_bug,
                    "Toggle `Inject Complete-Info Bug` to trigger `lint()`",
                ),
            ],
            Self::SubjectiveAssessments => vec![
                (
                    !cfg.hospital_feeder_mains_up && cfg.factory_feeder_mains_up,
                    "Hospital feeder DOWN while Factory feeder UP",
                ),
                (
                    snap.metrics.factory_drawn_watts == 1500
                        && !snap.metrics.east_mains_sensed_live,
                    "Verify Bank East on battery while Factory draws 1500W",
                ),
            ],
            Self::EmergentAllocation => vec![
                (
                    cfg.east_cell_watts == 400 && snap.metrics.hospital_grant_watts == 800,
                    "Observe Priority-1 partial offer (800W < 1000W)",
                ),
                (
                    snap.metrics.clinic_diesel_watts == 800,
                    "Observe strict Clinic firing 800W Diesel",
                ),
                (
                    !proposals.clinic_strict_800w || !cfg.clinic_accepts_ui,
                    "Relax Clinic strict mode or refuse UI to see partial Aux draw",
                ),
            ],
            Self::OpaqueHorizons => vec![
                (
                    cfg.enable_pierce_cell1 && cfg.bank_east_opaque,
                    "Verify `pierce_cell1` blocked while Bank East is Opaque",
                ),
                (
                    !cfg.bank_east_opaque && snap.metrics.pierce_drawn_watts == 500,
                    "Flip Bank East Transparent → watch 48V piercing activate!",
                ),
            ],
            Self::TargetVsScope => vec![
                (
                    cfg.enable_auditor_hijack && snap.metrics.hijack_drawn_watts == 0,
                    "Verify SiteAuditor witnesses grants while hijack is blocked",
                ),
                (
                    !cfg.ui_in_bank_east_scope,
                    "Drop `UiConsole` from Bank East scope → UI blind, grid unaffected!",
                ),
            ],
            Self::CausalLightCones => vec![
                (
                    snap.selected.is_some(),
                    "Click any promise chip to highlight J⁻ (amber) & J⁺ (violet)",
                ),
                (
                    !cfg.west_cell1_ok || !cfg.factory_feeder_mains_up,
                    "Perturb WestCell1 or Factory (outside J⁻) — selected promise stays invariant!",
                ),
            ],
            Self::FreeSandbox => vec![
                (
                    snap.active_ui_bindings > 0,
                    "Form at least one bilateral binding with UiConsole",
                ),
                (
                    !snap.lint_entries.is_empty(),
                    "Trigger a `graph.lint()` diagnostic (scope bug or opaque pierce)",
                ),
            ],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ui_agent::evaluate_world;

    #[test]
    fn all_eight_tutorial_chapters_evaluate_without_cycles() -> Result<(), String> {
        for ch in ChapterId::ALL {
            let (cfg, props, sel, xray) = ch.preset();
            let snap = evaluate_world(&cfg, props, sel, xray)?;
            if snap.total_promises < 20 {
                return Err(format!("chapter {ch:?} had too few promises"));
            }
            let (_, insight) = ch.live_insight(&cfg, &snap);
            if insight.is_empty() {
                return Err(format!("chapter {ch:?} had empty insight"));
            }
            if ch.checklist(&cfg, props, &snap).is_empty() {
                return Err(format!("chapter {ch:?} had empty checklist"));
            }
        }
        Ok(())
    }
}
