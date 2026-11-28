//! Minimalist 8-step interactive tutorial progression for `baugr` v0.8.0.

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
            Self::AutonomyAndUiAgent => "Autonomy",
            Self::ConditionalLawAndLint => "Conditional Law",
            Self::SubjectiveAssessments => "Subjective α",
            Self::EmergentAllocation => "Emergent Supply",
            Self::OpaqueHorizons => "Opaque Walls",
            Self::TargetVsScope => "Target vs Scope",
            Self::CausalLightCones => "Light Cones",
            Self::FreeSandbox => "Sandbox",
        }
    }

    #[must_use]
    pub const fn headline(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => "Even this UI cannot coerce another agent",
            Self::ConditionalLawAndLint => "Conditional promises & Complete Information",
            Self::SubjectiveAssessments => "No single global truth — reality is observer-local",
            Self::EmergentAllocation => "Emergent supply, priority & autonomous failover",
            Self::OpaqueHorizons => "Opaque boundaries seal internals from everyone",
            Self::TargetVsScope => "Target binds action; Scope grants observation",
            Self::CausalLightCones => "Semantic Spacetime causal light cones (J⁻ / J⁺)",
            Self::FreeSandbox => "Full autonomous microgrid sandbox",
        }
    }

    #[must_use]
    pub const fn summary(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => {
                "Every agent promises only its own behavior. This interface runs as Agent::UiConsole inside the graph—its proposals stay inert until a peer voluntarily accepts with a `-` promise."
            }
            Self::ConditionalLawAndLint => {
                "Bank East explicitly senses mains with `-sense_mains` before making `+grant` offers (+b | -c). Complete Information requires every grant recipient to be able to observe that premise."
            }
            Self::SubjectiveAssessments => {
                "Two observers reading the exact same `+Mains(5000W)` promise evaluate α(observer, p) independently—so one feeder can suffer an outage while another stays live."
            }
            Self::EmergentAllocation => {
                "230V AC supply emerges from healthy 48V interior cells and allocates by priority and voltage. Loads independently pull residual Aux, fire local Diesel, or fail over to Bank West."
            }
            Self::OpaqueHorizons => {
                "An opaque superagent hides interior sub-agents behind a non-piercing wall. Both UiConsole and Hospital's 48V direct tap are blocked until the boundary opens."
            }
            Self::TargetVsScope => {
                "Silent witnesses sit in `scope \\ target`: they observe grants without permission to draw power. Dropping UiConsole from scope blinds the UI without disturbing the grid."
            }
            Self::CausalLightCones => {
                "Baugr projects promises into Semantic Spacetime γ(3,4). Click any node to highlight its causes (J⁻) and effects (J⁺)—perturbing anything outside the cone leaves it invariant."
            }
            Self::FreeSandbox => {
                "Toggle agents, feeders, cells, boundaries, and UI consent freely. Open Inspect in the top-right anytime to explore every promise, `graph.lint()`, and γ(3,4) structure."
            }
        }
    }

    #[must_use]
    pub const fn formal_law(self) -> &'static str {
        match self {
            Self::AutonomyAndUiAgent => "Law I-c · autonomy_unaccepted_offer_inert",
            Self::ConditionalLawAndLint => "Burgess Def. L475 · +b | -c & lint()",
            Self::SubjectiveAssessments => "Observer-local α(observer, promise) -> V",
            Self::EmergentAllocation => "Burgess Lemma L1975 · inBoundary emergence",
            Self::OpaqueHorizons => "Law II · boundary_firewall_invariance",
            Self::TargetVsScope => "Law I-d · autonomy_untargeted_imposition_inert",
            Self::CausalLightCones => "Law III · causal_cone_invariance (γ(3,4))",
            Self::FreeSandbox => "baugr v0.8.0 · snapshot-pure · 0 cycles",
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
                false,
            ),
        }
    }

    /// Concise single-line reactive discovery prompt for the current stage.
    #[must_use]
    pub fn live_insight(self, cfg: &WorldConfig, snap: &UiSnapshot) -> (bool, String) {
        match self {
            Self::AutonomyAndUiAgent => match snap.shed_status {
                ProposalStatus::UnacceptedOffer => (
                    false,
                    String::from(
                        "UiConsole is proposing 600W, yet Hospital stays at 1000W. Click \"Accept UI (−)\" on Hospital to form a bilateral binding.",
                    ),
                ),
                ProposalStatus::BilaterallyBound => (
                    true,
                    format!(
                        "Bilateral binding formed — Hospital voluntarily dropped to {}W, freeing power for Clinic ({}W) and Lab ({}W).",
                        snap.metrics.hospital_req_watts,
                        snap.metrics.clinic_grant_watts,
                        snap.metrics.lab_east_watts
                    ),
                ),
                ProposalStatus::NotProposed => (
                    false,
                    String::from(
                        "Enable \"Offer +shed(600W)\" on UiConsole to propose a reduction.",
                    ),
                ),
            },
            Self::ConditionalLawAndLint => {
                if cfg.inject_complete_info_bug {
                    (
                        true,
                        format!(
                            "graph.lint() caught {} issue: Hospital relies on +grant_hospital but can no longer observe Bank East's -sense_mains.",
                            snap.lint_entries.len()
                        ),
                    )
                } else {
                    (
                        false,
                        String::from(
                            "0 lint issues. Click \"Hide -sense_mains from Hospital\" on Bank East to break Complete Information.",
                        ),
                    )
                }
            }
            Self::SubjectiveAssessments => {
                if cfg.hospital_feeder_mains_up == cfg.factory_feeder_mains_up {
                    (
                        false,
                        String::from(
                            "Both feeders currently agree. Flip just one breaker on the wires below to see divergent local realities.",
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Same +Mains(5000W) promise, two realities: Bank East senses {}, while Factory draws {}W.",
                            if snap.metrics.east_mains_sensed_live {
                                "LIVE"
                            } else {
                                "OUTAGE"
                            },
                            snap.metrics.factory_drawn_watts
                        ),
                    )
                }
            }
            Self::EmergentAllocation => {
                if snap.metrics.clinic_diesel_watts > 0 {
                    (
                        true,
                        format!(
                            "800W degraded mode: Hospital takes partial {}W, strict Clinic fires {}W Diesel, Lab hops to Bank West ({}W), 12V sensor ignored.",
                            snap.metrics.hospital_grant_watts,
                            snap.metrics.clinic_diesel_watts,
                            snap.metrics.lab_west_watts
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Adapted live: Hospital {}W · Clinic {}W (+{}W Aux) · Lab {}W · 12V sensor ignored.",
                            snap.metrics.hospital_drawn_watts,
                            snap.metrics.clinic_drawn_watts,
                            snap.metrics.clinic_aux_watts,
                            snap.metrics.lab_drawn_watts
                        ),
                    )
                }
            }
            Self::OpaqueHorizons => {
                if cfg.bank_east_opaque {
                    (
                        false,
                        String::from(
                            "Wall sealed: UiConsole is blind to EastCell 1–3 and Hospital's 48V tap is blocked. Click the wall lock on Bank East to open it.",
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Wall opened: UiConsole now observes EastCell 1–3 directly and Hospital's 48V tap breaches through ({}W).",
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
                            "Site Auditor witnesses {}W passively while hijack stays blocked (0W). Toggle \"In BankEast scope\" OFF on UiConsole.",
                            snap.metrics.auditor_witnessed_watts
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "UiConsole is now blind to Bank East ({} out of scope), yet Hospital still receives {}W uninterrupted.",
                            snap.hidden_by_scope, snap.metrics.hospital_grant_watts
                        ),
                    )
                }
            }
            Self::CausalLightCones => {
                let sel = snap.selected.map_or("none", PromiseKey::short_name);
                (
                    snap.selected.is_some(),
                    format!(
                        "Selected `{sel}`: {} causes in J⁻ (amber), {} effects in J⁺ (lavender). Flip dimmed WestCell1 or Factory—`{sel}` never changes.",
                        snap.selected_j_minus_count, snap.selected_j_plus_count
                    ),
                )
            }
            Self::FreeSandbox => (
                snap.lint_entries.is_empty(),
                format!(
                    "UiConsole observes {}/{} promises · {} bilateral UI binding(s) · {} lint issue(s).",
                    snap.observed_by_ui,
                    snap.total_promises,
                    snap.active_ui_bindings,
                    snap.lint_entries.len()
                ),
            ),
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
        }
        Ok(())
    }
}
