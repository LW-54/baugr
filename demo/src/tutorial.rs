//! 10-step atomic-to-composite interactive progression synced 1:1 with `paper/baugr.typ`.

use crate::grid::{PromiseKey, ScenarioScope, WorldConfig};
use crate::ui_agent::{ProposalStatus, UiProposals, UiSnapshot};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ChapterId {
    OnePromise,
    BilateralBinding,
    UiAsAgent,
    SubjectiveAlpha,
    ConditionalLaw,
    OpaqueHorizons,
    TargetVsScope,
    EmergentMicrogrid,
    CausalLightCones,
    FreeSandbox,
}

impl ChapterId {
    pub const ALL: [Self; 10] = [
        Self::OnePromise,
        Self::BilateralBinding,
        Self::UiAsAgent,
        Self::SubjectiveAlpha,
        Self::ConditionalLaw,
        Self::OpaqueHorizons,
        Self::TargetVsScope,
        Self::EmergentMicrogrid,
        Self::CausalLightCones,
        Self::FreeSandbox,
    ];

    #[cfg_attr(not(target_family = "wasm"), allow(dead_code))]
    #[must_use]
    pub fn from_code(code: &str) -> Option<Self> {
        match code.trim() {
            "1" | "01" => Some(Self::OnePromise),
            "2" | "02" => Some(Self::BilateralBinding),
            "3" | "03" => Some(Self::UiAsAgent),
            "4" | "04" => Some(Self::SubjectiveAlpha),
            "5" | "05" => Some(Self::ConditionalLaw),
            "6" | "06" => Some(Self::OpaqueHorizons),
            "7" | "07" => Some(Self::TargetVsScope),
            "8" | "08" => Some(Self::EmergentMicrogrid),
            "9" | "09" => Some(Self::CausalLightCones),
            "10" => Some(Self::FreeSandbox),
            _ => None,
        }
    }

    #[must_use]
    pub const fn number(self) -> &'static str {
        match self {
            Self::OnePromise => "01",
            Self::BilateralBinding => "02",
            Self::UiAsAgent => "03",
            Self::SubjectiveAlpha => "04",
            Self::ConditionalLaw => "05",
            Self::OpaqueHorizons => "06",
            Self::TargetVsScope => "07",
            Self::EmergentMicrogrid => "08",
            Self::CausalLightCones => "09",
            Self::FreeSandbox => "10",
        }
    }

    #[must_use]
    pub const fn short_title(self) -> &'static str {
        match self {
            Self::OnePromise => "Atom",
            Self::BilateralBinding => "+ Needs −",
            Self::UiAsAgent => "UI Agent",
            Self::SubjectiveAlpha => "Local α",
            Self::ConditionalLaw => "+b | −c",
            Self::OpaqueHorizons => "Opaque Wall",
            Self::TargetVsScope => "Scope",
            Self::EmergentMicrogrid => "Microgrid",
            Self::CausalLightCones => "Spacetime",
            Self::FreeSandbox => "Sandbox",
        }
    }

    #[must_use]
    pub const fn headline(self) -> &'static str {
        match self {
            Self::OnePromise => "One agent, one voluntary promise",
            Self::BilateralBinding => "Imposition fails: an offer (+) needs acceptance (−)",
            Self::UiAsAgent => "The twist: even this UI is just an agent",
            Self::SubjectiveAlpha => "No single global truth — reality is observer-local",
            Self::ConditionalLaw => "Conditional promises (+b | −c) & Complete Information",
            Self::OpaqueHorizons => "Superagents & opaque event horizons",
            Self::TargetVsScope => "Target binds action; Scope grants observation",
            Self::EmergentMicrogrid => "Full composition: emergent priority & failover",
            Self::CausalLightCones => "Semantic Spacetime γ(3,4) & causal light cones",
            Self::FreeSandbox => "Full autonomous microgrid sandbox",
        }
    }

    #[must_use]
    pub const fn summary(self) -> &'static str {
        match self {
            Self::OnePromise => {
                "An agent can only promise its own behavior. Alice publishes a single +230V AC offer targeting Bob—literally 1 promise inside the graph."
            }
            Self::BilateralBinding => {
                "Pushing a + offer at Bob is an imposition—causally inert until Bob voluntarily publishes a matching − acceptance targeting Alice."
            }
            Self::UiAsAgent => {
                "This interface runs as Agent::UiConsole merged via graph.merge. Its +shed(600W) proposal stays inert until Hospital voluntarily emits a − acceptance."
            }
            Self::SubjectiveAlpha => {
                "Hospital and Factory observe the exact same +Mains(5000W) promise yet evaluate α(observer, p) locally—so one feeder can fail while the other runs live."
            }
            Self::ConditionalLaw => {
                "Bank East declares −sense_mains before conditioning its own +grant_hospital offer. Complete Information requires Hospital to be able to observe that premise."
            }
            Self::OpaqueHorizons => {
                "Marking Bank East opaque seals its 48V cells behind a hard event horizon—blocking both UiConsole and Hospital's 48V tap while allowing emergent 230V supply."
            }
            Self::TargetVsScope => {
                "SiteAuditor sits in scope \\ target: it witnesses power grants passively while its hijack stays blocked (0W). Removing UiConsole from scope blinds only the UI."
            }
            Self::EmergentMicrogrid => {
                "Every atom composes via graph.merge: degraded 800W cells yield a partial P1 grant, strict Clinic fires 800W Diesel, Lab hops to Bank West, and 12V is ignored."
            }
            Self::CausalLightCones => {
                "Baugr projects promises into Semantic Spacetime γ(3,4). Select any node to see its causes and effects—perturbing anything outside the cone leaves it invariant."
            }
            Self::FreeSandbox => {
                "Toggle feeders, cells, opacity, scope, and UI consent freely. Open Inspect anytime to inspect individual promises, graph.lint(), and γ(3,4) geometry."
            }
        }
    }

    #[must_use]
    pub const fn formal_law(self) -> &'static str {
        match self {
            Self::OnePromise => "Atom · Promise<A, B, V> · Polarity::Plus",
            Self::BilateralBinding => "Law I-c · Bilateral Promise Law (+ / −)",
            Self::UiAsAgent => "Law I-c · autonomy_unaccepted_offer_inert",
            Self::SubjectiveAlpha => "Observer-local α(observer, promise) -> V",
            Self::ConditionalLaw => "Burgess Def. L475 · +b | −c & graph.lint()",
            Self::OpaqueHorizons => "Law II · opaque_event_horizon_cut",
            Self::TargetVsScope => "Law I-d · autonomy_untargeted_imposition_inert",
            Self::EmergentMicrogrid => "Burgess Lemma L1975 · inBoundary emergence",
            Self::CausalLightCones => "Law III · perturbation_in_reverse_cone",
            Self::FreeSandbox => "baugr v0.8.0 · 27 Lean 4 theorems · 0 sorryAx",
        }
    }

    /// Returns `(WorldConfig, UiProposals, initial_selected_promise, initial_xray)`.
    #[must_use]
    pub fn preset(self) -> (WorldConfig, UiProposals, Option<PromiseKey>, bool) {
        self.preset_named(None)
    }

    /// Applies an optional paper counterfactual preset name (`data-preset` in `paper/baugr.typ`).
    #[must_use]
    pub fn preset_named(
        self,
        name: Option<&str>,
    ) -> (WorldConfig, UiProposals, Option<PromiseKey>, bool) {
        let preset = name.unwrap_or("default");
        match self {
            Self::OnePromise => (
                WorldConfig {
                    scope: ScenarioScope::Step01Atom,
                    alice_offers_power: preset != "off",
                    bob_accepts_alice: false,
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::AliceOffer),
                false,
            ),
            Self::BilateralBinding => (
                WorldConfig {
                    scope: ScenarioScope::Step02Bilateral,
                    alice_offers_power: true,
                    bob_accepts_alice: preset == "accepted",
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(if preset == "accepted" {
                    PromiseKey::BobAccept
                } else {
                    PromiseKey::AliceOffer
                }),
                false,
            ),
            Self::UiAsAgent => (
                WorldConfig {
                    scope: ScenarioScope::Step03UiAgent,
                    hospital_accepts_ui: preset == "accepted",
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
            Self::SubjectiveAlpha => {
                let (h_up, f_up) = match preset {
                    "both-up" => (true, true),
                    "both-down" => (false, false),
                    _ => (false, true),
                };
                (
                    WorldConfig {
                        scope: ScenarioScope::Step04Subjective,
                        hospital_feeder_mains_up: h_up,
                        factory_feeder_mains_up: f_up,
                        ..WorldConfig::default()
                    },
                    UiProposals::default(),
                    Some(PromiseKey::MainsSupply),
                    false,
                )
            }
            Self::ConditionalLaw => (
                WorldConfig {
                    scope: ScenarioScope::Step05Conditional,
                    hospital_feeder_mains_up: false,
                    inject_complete_info_bug: preset == "bug",
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::EastGrantHospital),
                false,
            ),
            Self::OpaqueHorizons => (
                WorldConfig {
                    scope: ScenarioScope::Step06Opaque,
                    east_cell1_ok: true,
                    east_cell2_ok: true,
                    east_cell3_ok: true,
                    bank_east_opaque: preset != "opened",
                    enable_pierce_cell1: true,
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::HospitalPierceCell1),
                preset == "xray",
            ),
            Self::TargetVsScope => (
                WorldConfig {
                    scope: ScenarioScope::Step07Scope,
                    enable_auditor_hijack: true,
                    ui_in_bank_east_scope: preset != "blind-ui",
                    ..WorldConfig::default()
                },
                UiProposals::default(),
                Some(PromiseKey::AuditorHijack),
                false,
            ),
            Self::EmergentMicrogrid => match preset {
                "healthy-outage" => (
                    WorldConfig {
                        scope: ScenarioScope::FullMicrogrid,
                        east_cell_watts: 800,
                        east_cell1_ok: false,
                        east_cell2_ok: true,
                        east_cell3_ok: true,
                        ..WorldConfig::default()
                    },
                    UiProposals::default(),
                    Some(PromiseKey::EastGrantClinic),
                    true,
                ),
                "shed-cascade" => (
                    WorldConfig {
                        scope: ScenarioScope::FullMicrogrid,
                        east_cell_watts: 800,
                        hospital_accepts_ui: true,
                        ..WorldConfig::default()
                    },
                    UiProposals {
                        shed_hospital_600w: true,
                        ..UiProposals::default()
                    },
                    Some(PromiseKey::HospitalReq),
                    true,
                ),
                _ => (
                    WorldConfig {
                        scope: ScenarioScope::FullMicrogrid,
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
            },
            Self::CausalLightCones => {
                let sel = match preset {
                    "hospital-draw" => PromiseKey::HospitalDraw,
                    "clinic-diesel" => PromiseKey::ClinicDiesel,
                    _ => PromiseKey::ClinicAux,
                };
                (
                    WorldConfig {
                        scope: ScenarioScope::FullMicrogrid,
                        ..WorldConfig::default()
                    },
                    UiProposals::default(),
                    Some(sel),
                    true,
                )
            }
            Self::FreeSandbox => (
                WorldConfig {
                    scope: ScenarioScope::FullMicrogrid,
                    enable_pierce_cell1: preset == "chaos",
                    enable_auditor_hijack: preset == "chaos",
                    inject_complete_info_bug: preset == "chaos",
                    ..WorldConfig::default()
                },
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
            Self::OnePromise => {
                if cfg.alice_offers_power {
                    (
                        true,
                        format!(
                            "1 promise active in graph ({} Thing · {} Event · {} Concept). Toggle Alice's offer off or open Inspect to verify.",
                            snap.sst.things, snap.sst.events, snap.sst.concepts
                        ),
                    )
                } else {
                    (
                        false,
                        String::from(
                            "0 promises in graph. Toggle \"Offer +230V (500W)\" on Alice to emit the first autonomous promise.",
                        ),
                    )
                }
            }
            Self::BilateralBinding => {
                if snap.metrics.bob_drawn_watts > 0 {
                    (
                        true,
                        format!(
                            "Bilateral + / − binding formed: Bob voluntarily draws {}W ({} causal +L edge in γ(3,4)).",
                            snap.metrics.bob_drawn_watts, snap.sst.leads_to_edges
                        ),
                    )
                } else if !cfg.alice_offers_power && cfg.bob_accepts_alice {
                    (
                        false,
                        String::from(
                            "Bob accepts (− 230V, ≤500W), but Alice is not emitting a + offer. Toggle \"Offer +230V (500W)\" on Alice.",
                        ),
                    )
                } else if !cfg.alice_offers_power {
                    (
                        false,
                        String::from(
                            "Neither agent is promising yet. Enable Alice's +230V (500W) offer and Bob's voluntary (−) acceptance.",
                        ),
                    )
                } else {
                    (
                        false,
                        String::from(
                            "Alice pushes +230V (500W), yet Bob draws 0W (0 +L edges). Enable Bob's voluntary \"Accept −230V (≤500W)\" to form a binding.",
                        ),
                    )
                }
            }
            Self::UiAsAgent => match snap.shed_status {
                ProposalStatus::UnacceptedOffer => (
                    false,
                    String::from(
                        "UiConsole proposes 600W, yet Hospital stays at 1000W. Click \"Accept UI (−)\" on Hospital to form a bilateral binding.",
                    ),
                ),
                ProposalStatus::BilaterallyBound => (
                    true,
                    format!(
                        "Bilateral binding formed — Hospital dropped to {}W, freeing power for Clinic ({}W) and dropping Aux to {}W.",
                        snap.metrics.hospital_req_watts,
                        snap.metrics.clinic_grant_watts,
                        snap.metrics.clinic_aux_watts
                    ),
                ),
                ProposalStatus::NotProposed => (
                    false,
                    String::from(
                        "Enable \"Offer +shed(600W)\" on UiConsole to propose a load reduction.",
                    ),
                ),
            },
            Self::SubjectiveAlpha => {
                if cfg.hospital_feeder_mains_up == cfg.factory_feeder_mains_up {
                    (
                        false,
                        String::from(
                            "Both feeders currently agree. Flip just one local breaker on the wires below to create divergent observer-local realities.",
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Same +Mains(5000W) promise, two realities: Hospital feeder reads {}, while Factory draws {}W.",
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
            Self::ConditionalLaw => {
                if cfg.inject_complete_info_bug {
                    (
                        true,
                        format!(
                            "graph.lint() caught {} issue: Hospital relies on +grant_hospital but cannot observe Bank East's −sense_mains.",
                            snap.lint_entries.len()
                        ),
                    )
                } else {
                    (
                        false,
                        String::from(
                            "0 lint issues. Click \"Hide −sense_mains from Hospital\" on Bank East to break Complete Information.",
                        ),
                    )
                }
            }
            Self::OpaqueHorizons => {
                if cfg.bank_east_opaque {
                    (
                        false,
                        String::from(
                            "Wall sealed: UiConsole is blind to EastCell 1–3 and Hospital's 48V tap is blocked (0W). Click the wall lock to open it.",
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "Wall opened: UiConsole observes EastCell 1–3 directly and Hospital's 48V tap pierces through ({}W).",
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
                            "SiteAuditor witnesses {}W passively while hijack stays blocked (0W). Toggle \"In BankEast scope\" OFF on UiConsole.",
                            snap.metrics.auditor_witnessed_watts
                        ),
                    )
                } else {
                    (
                        true,
                        format!(
                            "UiConsole is now blind to Bank East ({} out of scope), yet Hospital still draws {}W uninterrupted.",
                            snap.hidden_by_scope, snap.metrics.hospital_grant_watts
                        ),
                    )
                }
            }
            Self::EmergentMicrogrid => {
                if snap.metrics.clinic_diesel_watts > 0 {
                    (
                        true,
                        format!(
                            "800W degraded mode: P1 takes partial {}W, strict Clinic fires {}W Diesel, Lab hops to Bank West ({}W), 12V ignored.",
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
            Self::CausalLightCones => {
                let sel = snap.selected.map_or("none", PromiseKey::short_name);
                (
                    snap.selected.is_some(),
                    format!(
                        "Selected `{sel}`: {} reverse causes (amber), {} forward effects (lavender). Flip dimmed WestCell1 or Factory — `{sel}` stays invariant.",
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

    fn check(cond: bool, msg: &str) -> Result<(), String> {
        if cond { Ok(()) } else { Err(String::from(msg)) }
    }

    #[test]
    fn all_ten_steps_and_progressive_graph_sizes_work_cleanly() -> Result<(), String> {
        for ch in ChapterId::ALL {
            let (cfg, props, sel, xray) = ch.preset();
            let snap = evaluate_world(&cfg, props, sel, xray)?;
            let (_, insight) = ch.live_insight(&cfg, &snap);
            check(!insight.is_empty(), "chapter had empty insight")?;

            match ch {
                ChapterId::OnePromise => {
                    check(
                        snap.total_promises == 1 && snap.metrics.alice_offer_watts == 500,
                        "step 01 must have 1 promise offering 500W",
                    )?;
                    check(snap.lint_entries.is_empty(), "step 01 must have 0 lint")?;
                    check(
                        ChapterId::from_code("01") == Some(ChapterId::OnePromise)
                            && ChapterId::from_code("10") == Some(ChapterId::FreeSandbox),
                        "from_code parses 01..10",
                    )?;
                }
                ChapterId::BilateralBinding => {
                    check(
                        snap.total_promises == 1 && snap.metrics.bob_drawn_watts == 0,
                        "step 02 default must block imposition",
                    )?;
                    let (cfg2, props2, sel2, xray2) = ch.preset_named(Some("accepted"));
                    let snap2 = evaluate_world(&cfg2, props2, sel2, xray2)?;
                    check(
                        snap2.total_promises == 2
                            && snap2.metrics.bob_drawn_watts == 500
                            && snap2.sst.leads_to_edges == 1,
                        "step 02 accepted must draw 500W with 1 +LeadsTo edge",
                    )?;
                }
                ChapterId::UiAsAgent => {
                    check(
                        snap.total_promises < 15 && snap.lint_entries.is_empty(),
                        "step 03 must be focused and 0 lint",
                    )?;
                }
                ChapterId::SubjectiveAlpha => {
                    check(
                        snap.total_promises == 4 && snap.lint_entries.is_empty(),
                        "step 04 must have 4 promises and 0 lint",
                    )?;
                }
                ChapterId::ConditionalLaw => {
                    check(snap.lint_entries.is_empty(), "step 05 default 0 lint")?;
                    let (cfg_bug, p_bug, s_bug, x_bug) = ch.preset_named(Some("bug"));
                    let snap_bug = evaluate_world(&cfg_bug, p_bug, s_bug, x_bug)?;
                    check(
                        snap_bug
                            .lint_entries
                            .iter()
                            .any(|e| e.kind == "IncompleteInformation"),
                        "step 05 bug preset must fire IncompleteInformation",
                    )?;
                }
                ChapterId::OpaqueHorizons => {
                    check(
                        snap.metrics.pierce_drawn_watts == 0 && snap.hidden_by_wall == 3,
                        "step 06 sealed must hide 3 cells and block pierce",
                    )?;
                }
                ChapterId::TargetVsScope => {
                    check(
                        snap.metrics.auditor_witnessed_watts == 1000
                            && snap.metrics.hijack_drawn_watts == 0,
                        "step 07 auditor witnesses 1000W and hijack blocked",
                    )?;
                }
                ChapterId::EmergentMicrogrid
                | ChapterId::CausalLightCones
                | ChapterId::FreeSandbox => {
                    check(
                        snap.total_promises >= 25,
                        "full steps must compose full site",
                    )?;
                }
            }
        }
        Ok(())
    }
}
