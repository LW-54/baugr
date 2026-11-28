//! GPUI 0.2.2 interactive tutorial & microgrid presentation layer.
//!
//! Notice the strict Promise Theory boundary: `MicrogridStudio` NEVER reads raw grid
//! internals directly — every card in the topology renders strictly from `UiSnapshot`
//! filtered through `graph.can_observe(&Agent::UiConsole, promise_id)`!

use baugr::Polarity;
use gpui::{
    Context, Div, FocusHandle, FontWeight, Hsla, SharedString, Stateful, Window, actions, div,
    prelude::*, px, rgb, rgba,
};

actions!(
    baugr_demo,
    [
        NextChapter,
        PrevChapter,
        ToggleXray,
        ResetChapter,
        ClearSelection,
        CloseWindow
    ]
);

use crate::grid::{Agent, PromiseKey, WorldConfig};
use crate::tutorial::ChapterId;
use crate::ui_agent::{
    ConeRelation, EpistemicView, PromiseCardView, ProposalStatus, UiProposals, UiSnapshot,
    evaluate_world,
};

// ============================================================================
// Palette Constants (Calm Architectural Dark Slate)
// ============================================================================

const BG_CANVAS: u32 = 0x000b_0f17;
const BG_PANEL: u32 = 0x0011_1827;
const BG_CARD: u32 = 0x0016_1e2e;
const BG_CHIP: u32 = 0x001c_263b;
const BG_CHIP_HOVER: u32 = 0x0024_304a;
const BORDER_SUBTLE: u32 = 0x0026_3248;
const BORDER_STRONG: u32 = 0x003b_4d6e;

const TEXT_PRIMARY: u32 = 0x00f1_f5f9;
const TEXT_SECONDARY: u32 = 0x0094_a3b8;
const TEXT_MUTED: u32 = 0x0064_748b;

const ACCENT_CYAN: u32 = 0x0022_d3ee;
const ACCENT_EMERALD: u32 = 0x0034_d399;
const ACCENT_SKY: u32 = 0x0038_bdf8;
const ACCENT_AMBER: u32 = 0x00fb_bf24;
const ACCENT_VIOLET: u32 = 0x00c0_84fc;
const ACCENT_ROSE: u32 = 0x00fb_7185;

// ============================================================================
// Root GPUI View Entity
// ============================================================================

pub struct MicrogridStudio {
    focus_handle: FocusHandle,
    chapter: ChapterId,
    world: WorldConfig,
    proposals: UiProposals,
    selected: Option<PromiseKey>,
    xray_enabled: bool,
    snapshot: UiSnapshot,
    eval_error: Option<String>,
}

impl MicrogridStudio {
    #[must_use]
    pub fn new(window: &mut Window, cx: &mut Context<Self>) -> Self {
        let focus_handle = cx.focus_handle();
        focus_handle.focus(window, cx);
        let chapter = ChapterId::AutonomyAndUiAgent;
        let (world, proposals, selected, xray_enabled) = chapter.preset();
        let (snapshot, eval_error) = Self::compute(&world, proposals, selected, xray_enabled);
        Self {
            focus_handle,
            chapter,
            world,
            proposals,
            selected,
            xray_enabled,
            snapshot,
            eval_error,
        }
    }

    fn compute(
        world: &WorldConfig,
        proposals: UiProposals,
        selected: Option<PromiseKey>,
        xray_enabled: bool,
    ) -> (UiSnapshot, Option<String>) {
        match evaluate_world(world, proposals, selected, xray_enabled) {
            Ok(snap) => (snap, None),
            Err(err) => {
                let fallback =
                    evaluate_world(&WorldConfig::default(), UiProposals::default(), None, false);
                match fallback {
                    Ok(snap) => (snap, Some(err)),
                    Err(e2) => (
                        UiSnapshot {
                            cards: std::collections::BTreeMap::new(),
                            by_agent: std::collections::BTreeMap::new(),
                            total_promises: 0,
                            observed_by_ui: 0,
                            hidden_by_wall: 0,
                            hidden_by_scope: 0,
                            shed_status: ProposalStatus::NotProposed,
                            strict_status: ProposalStatus::NotProposed,
                            reserve_status: ProposalStatus::NotProposed,
                            active_ui_bindings: 0,
                            lint_entries: Vec::new(),
                            sst: crate::ui_agent::SstSummary {
                                things: 0,
                                events: 0,
                                concepts: 0,
                                leads_to_edges: 0,
                                contains_edges: 0,
                                expresses_edges: 0,
                                causal_sources: 0,
                                causal_sinks: 0,
                                causal_hubs: 0,
                            },
                            east_dir: crate::ui_agent::DirectorySummary {
                                interior_agents: 0,
                                interior_promises: 0,
                                surface_promises: 0,
                            },
                            west_dir: crate::ui_agent::DirectorySummary {
                                interior_agents: 0,
                                interior_promises: 0,
                                surface_promises: 0,
                            },
                            selected: None,
                            selected_j_minus_count: 0,
                            selected_j_plus_count: 0,
                            metrics: crate::ui_agent::LiveOutcomeMetrics {
                                hospital_req_watts: 0,
                                hospital_grant_watts: 0,
                                hospital_drawn_watts: 0,
                                clinic_grant_watts: 0,
                                clinic_drawn_watts: 0,
                                clinic_aux_watts: 0,
                                clinic_diesel_watts: 0,
                                lab_east_watts: 0,
                                lab_west_watts: 0,
                                lab_drawn_watts: 0,
                                factory_drawn_watts: 0,
                                dc_grant_watts: 0,
                                pierce_drawn_watts: 0,
                                hijack_drawn_watts: 0,
                                auditor_witnessed_watts: 0,
                                east_mains_sensed_live: false,
                            },
                        },
                        Some(format!("{err} / {e2}")),
                    ),
                }
            }
        }
    }

    fn recompute(&mut self, cx: &mut Context<Self>) {
        let (snap, err) = Self::compute(
            &self.world,
            self.proposals,
            self.selected,
            self.xray_enabled,
        );
        self.snapshot = snap;
        self.eval_error = err;
        cx.notify();
    }

    fn load_chapter(&mut self, chapter: ChapterId, cx: &mut Context<Self>) {
        self.chapter = chapter;
        let (world, proposals, selected, xray_enabled) = chapter.preset();
        self.world = world;
        self.proposals = proposals;
        self.selected = selected;
        self.xray_enabled = xray_enabled;
        self.recompute(cx);
    }

    fn step_chapter(&mut self, forward: bool, cx: &mut Context<Self>) {
        let idx = ChapterId::ALL
            .iter()
            .position(|&c| c == self.chapter)
            .unwrap_or(0);
        let next_idx = if forward {
            idx.saturating_add(1)
                .min(ChapterId::ALL.len().saturating_sub(1))
        } else {
            idx.saturating_sub(1)
        };
        if let Some(&next) = ChapterId::ALL.get(next_idx) {
            self.load_chapter(next, cx);
        }
    }

    // ========================================================================
    // Header Bar
    // ========================================================================

    fn render_header(&self, cx: &mut Context<Self>) -> Div {
        let lint_count = self.snapshot.lint_entries.len();
        let lint_color = if lint_count == 0 {
            rgb(ACCENT_EMERALD)
        } else {
            rgb(ACCENT_ROSE)
        };

        div()
            .w_full()
            .px_4()
            .py_3()
            .bg(rgb(BG_PANEL))
            .border_b_1()
            .border_color(rgb(BORDER_SUBTLE))
            .flex()
            .flex_row()
            .flex_wrap()
            .items_center()
            .justify_between()
            .gap_3()
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap(px(2.0))
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap_2()
                            .child(
                                div()
                                    .text_base()
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(rgb(TEXT_PRIMARY))
                                    .child("BAUGR"),
                            )
                            .child(badge(
                                "v0.8.0 · Bilateral Promise Law",
                                rgba(0x22d3_ee22),
                                rgb(ACCENT_CYAN),
                            ))
                            .child(badge(
                                "UI = Agent::UiConsole",
                                rgba(0x34d3_9922),
                                rgb(ACCENT_EMERALD),
                            )),
                    )
                    .child(div().text_xs().text_color(rgb(TEXT_SECONDARY)).child(
                        "Autonomous Hospital Microgrid & Promise Theory Studio · Keys: [ / ] chapters · x xray · r reset · esc clear",
                    )),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .flex_wrap()
                    .items_center()
                    .gap_2()
                    .child(kpi_pill(
                        "UI Observed",
                        format!(
                            "{}/{}",
                            self.snapshot.observed_by_ui, self.snapshot.total_promises
                        ),
                        rgb(ACCENT_CYAN),
                    ))
                    .child(kpi_pill(
                        "UI Bindings",
                        format!("{}/3", self.snapshot.active_ui_bindings),
                        if self.snapshot.active_ui_bindings > 0 {
                            rgb(ACCENT_EMERALD)
                        } else {
                            rgb(ACCENT_AMBER)
                        },
                    ))
                    .child(kpi_pill(
                        "graph.lint()",
                        if lint_count == 0 {
                            String::from("0 issues")
                        } else {
                            format!("{lint_count} issues")
                        },
                        lint_color,
                    ))
                    .child(kpi_pill(
                        "SST γ(3,4)",
                        format!(
                            "{}t · {}e · {}L",
                            self.snapshot.sst.things,
                            self.snapshot.sst.events,
                            self.snapshot.sst.leads_to_edges
                        ),
                        rgb(ACCENT_VIOLET),
                    ))
                    .child(
                        action_button(
                            "header-xray",
                            if self.xray_enabled {
                                "X-Ray: ON"
                            } else {
                                "X-Ray: OFF"
                            },
                            self.xray_enabled,
                            rgb(ACCENT_VIOLET),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.xray_enabled = !this.xray_enabled;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        action_button("header-reset", "Reset Chapter", false, rgb(ACCENT_SKY))
                            .on_click(cx.listener(|this, _, _, cx| {
                                let ch = this.chapter;
                                this.load_chapter(ch, cx);
                            })),
                    )
                    .child(
                        action_button("header-paper", "Paper (PDF) ↗", false, rgb(ACCENT_EMERALD))
                            .on_click(cx.listener(|_, _, _, cx| {
                                #[cfg(target_family = "wasm")]
                                cx.open_url("baugr.pdf");
                                #[cfg(not(target_family = "wasm"))]
                                cx.open_url("https://lw-54.github.io/baugr/baugr.pdf");
                            })),
                    ),
            )
    }

    // ========================================================================
    // Left Rail: Interactive 8-Chapter Tutorial
    // ========================================================================

    fn render_tutorial_rail(&self, cx: &mut Context<Self>) -> Stateful<Div> {
        let (goal_hit, insight) = self.chapter.live_insight(&self.world, &self.snapshot);
        let checklist = self
            .chapter
            .checklist(&self.world, self.proposals, &self.snapshot);

        div()
            .id("tutorial-rail")
            .w(px(320.0))
            .h_full()
            .overflow_y_scroll()
            .bg(rgb(BG_PANEL))
            .border_r_1()
            .border_color(rgb(BORDER_SUBTLE))
            .p_3()
            .flex()
            .flex_col()
            .gap_3()
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(TEXT_SECONDARY))
                            .child("INTERACTIVE TUTORIAL"),
                    )
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .gap_1()
                            .child(small_nav_btn("prev-ch", "← Prev").on_click(cx.listener(
                                |this, _, _, cx| {
                                    this.step_chapter(false, cx);
                                },
                            )))
                            .child(small_nav_btn("next-ch", "Next →").on_click(cx.listener(
                                |this, _, _, cx| {
                                    this.step_chapter(true, cx);
                                },
                            ))),
                    ),
            )
            // Chapter selector list
            .child(div().flex().flex_col().gap(px(4.0)).children(
                ChapterId::ALL.into_iter().enumerate().map(|(ix, ch)| {
                    let active = ch == self.chapter;
                    div()
                        .id(("ch-tab", ix))
                        .px_2()
                        .py(px(6.0))
                        .rounded_md()
                        .cursor_pointer()
                        .border_1()
                        .border_color(if active {
                            rgb(ACCENT_CYAN)
                        } else {
                            rgb(BORDER_SUBTLE)
                        })
                        .bg(if active {
                            rgba(0x22d3_ee1c)
                        } else {
                            rgb(BG_CARD)
                        })
                        .hover(|s| s.bg(rgb(BG_CHIP_HOVER)))
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap_2()
                        .child(
                            div()
                                .text_xs()
                                .font_weight(FontWeight::BOLD)
                                .text_color(if active {
                                    rgb(ACCENT_CYAN)
                                } else {
                                    rgb(TEXT_MUTED)
                                })
                                .child(ch.number()),
                        )
                        .child(
                            div()
                                .text_xs()
                                .font_weight(if active {
                                    FontWeight::SEMIBOLD
                                } else {
                                    FontWeight::NORMAL
                                })
                                .text_color(if active {
                                    rgb(TEXT_PRIMARY)
                                } else {
                                    rgb(TEXT_SECONDARY)
                                })
                                .child(ch.short_title()),
                        )
                        .on_click(cx.listener(move |this, _, _, cx| {
                            this.load_chapter(ch, cx);
                        }))
                }),
            ))
            // Active chapter philosophy card
            .child(
                div()
                    .p_3()
                    .rounded_lg()
                    .bg(rgb(BG_CARD))
                    .border_1()
                    .border_color(rgb(BORDER_STRONG))
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .text_sm()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(TEXT_PRIMARY))
                            .child(self.chapter.headline()),
                    )
                    .child(badge(
                        self.chapter.formal_law(),
                        rgba(0xc084_fc1e),
                        rgb(ACCENT_VIOLET),
                    ))
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_PRIMARY))
                            .child(self.chapter.philosophy()),
                    )
                    .child(
                        div()
                            .pt_1()
                            .border_t_1()
                            .border_color(rgb(BORDER_SUBTLE))
                            .flex()
                            .flex_col()
                            .gap(px(3.0))
                            .child(
                                div()
                                    .text_xs()
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(rgb(ACCENT_SKY))
                                    .child("In Baugr Code"),
                            )
                            .child(
                                div()
                                    .text_xs()
                                    .text_color(rgb(TEXT_SECONDARY))
                                    .child(self.chapter.in_practice()),
                            ),
                    ),
            )
            // Live reactive banner
            .child(
                div()
                    .p_3()
                    .rounded_lg()
                    .border_1()
                    .border_color(if goal_hit {
                        rgb(ACCENT_EMERALD)
                    } else {
                        rgb(ACCENT_AMBER)
                    })
                    .bg(if goal_hit {
                        rgba(0x34d3_9918)
                    } else {
                        rgba(0xfbbf_2418)
                    })
                    .flex()
                    .flex_col()
                    .gap_1()
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(if goal_hit {
                                rgb(ACCENT_EMERALD)
                            } else {
                                rgb(ACCENT_AMBER)
                            })
                            .child(if goal_hit {
                                "LIVE DISCOVERY CONFIRMED"
                            } else {
                                "WHAT'S HAPPENING RIGHT NOW"
                            }),
                    )
                    .child(div().text_xs().text_color(rgb(TEXT_PRIMARY)).child(insight)),
            )
            // Interactive checklist
            .child(
                div()
                    .p_3()
                    .rounded_lg()
                    .bg(rgb(BG_CARD))
                    .border_1()
                    .border_color(rgb(BORDER_SUBTLE))
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(TEXT_SECONDARY))
                            .child("TRY THIS"),
                    )
                    .children(checklist.into_iter().map(|(done, label)| {
                        div()
                            .flex()
                            .flex_row()
                            .items_start()
                            .gap_2()
                            .child(
                                div()
                                    .text_xs()
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(if done {
                                        rgb(ACCENT_EMERALD)
                                    } else {
                                        rgb(TEXT_MUTED)
                                    })
                                    .child(if done { "✓" } else { "○" }),
                            )
                            .child(
                                div()
                                    .text_xs()
                                    .text_color(if done {
                                        rgb(TEXT_PRIMARY)
                                    } else {
                                        rgb(TEXT_SECONDARY)
                                    })
                                    .child(label),
                            )
                    })),
            )
    }

    // ========================================================================
    // Center Stage: Live Microgrid Promise Topology (Filtered by UiConsole!)
    // ========================================================================

    fn render_topology_canvas(&self, cx: &mut Context<Self>) -> Stateful<Div> {
        div()
            .id("topology-canvas")
            .flex_1()
            .h_full()
            .overflow_y_scroll()
            .p_4()
            .flex()
            .flex_col()
            .gap_4()
            // Legend & click hint
            .child(
                div()
                    .px_3()
                    .py_2()
                    .rounded_lg()
                    .bg(rgb(BG_PANEL))
                    .border_1()
                    .border_color(rgb(BORDER_SUBTLE))
                    .flex()
                    .flex_row()
                    .flex_wrap()
                    .items_center()
                    .justify_between()
                    .gap_2()
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_SECONDARY))
                            .child("Click any promise chip to trace its Semantic Spacetime causal light cone (J⁻ causes & J⁺ effects)"),
                    )
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap_2()
                            .child(badge("+ Offer", rgba(0x34d3_9922), rgb(ACCENT_EMERALD)))
                            .child(badge("- Accept", rgba(0x38bd_f822), rgb(ACCENT_SKY)))
                            .child(badge("J⁻ Cause", rgba(0xfbbf_2422), rgb(ACCENT_AMBER)))
                            .child(badge("J⁺ Effect", rgba(0xc084_fc22), rgb(ACCENT_VIOLET))),
                    ),
            )
            // Tier 0: Upstream Supplies + UiConsole Agent
            .child(section_label(
                "TIER 0 · UPSTREAM SUPPLIES & UI AGENT (MERGED VIA graph.merge)",
            ))
            .child(
                div()
                    .w_full()
                    .flex()
                    .flex_row()
                    .gap_3()
                    .child(self.render_agent_card(
                        Agent::Mains,
                        "230V utility feeder · assessed locally per observer",
                        false,
                        cx,
                    ))
                    .child(self.render_agent_card(
                        Agent::Aux,
                        "230V / 500W secondary bus targeting Clinic",
                        false,
                        cx,
                    ))
                    .child(self.render_ui_agent_card(cx)),
            )
            // Tier 1: Opaque Superagents (BankEast & BankWest)
            .child(section_label(
                "TIER 1 · SUPERAGENTS & OPAQUE EVENT HORIZONS (inBoundary EMERGENCE)",
            ))
            .child(
                div()
                    .w_full()
                    .flex()
                    .flex_row()
                    .gap_3()
                    .child(self.render_superagent_bank(
                        Agent::BankEast,
                        &[Agent::EastCell1, Agent::EastCell2, Agent::EastCell3],
                        self.world.bank_east_opaque,
                        &self.snapshot.east_dir,
                        cx,
                    ))
                    .child(self.render_superagent_bank(
                        Agent::BankWest,
                        &[Agent::WestCell1],
                        true,
                        &self.snapshot.west_dir,
                        cx,
                    )),
            )
            // Tier 2: Autonomous Loads & Silent Witness
            .child(section_label(
                "TIER 2 · AUTONOMOUS LOADS & SILENT WITNESS (scope \\ target)",
            ))
            .child(
                div()
                    .w_full()
                    .flex()
                    .flex_row()
                    .gap_3()
                    .child(self.render_agent_card(
                        Agent::Hospital,
                        if self.world.hospital_accepts_ui {
                            "Priority 1 · Accepts UI (-)"
                        } else {
                            "Priority 1 · Refuses UI (no `-`)"
                        },
                        false,
                        cx,
                    ))
                    .child(self.render_agent_card(
                        Agent::Clinic,
                        if self.world.clinic_accepts_ui {
                            "Priority 2 · Aux + Diesel · Accepts UI (-)"
                        } else {
                            "Priority 2 · Aux + Diesel · Refuses UI"
                        },
                        false,
                        cx,
                    ))
                    .child(self.render_agent_card(
                        Agent::Lab,
                        "Priority 3 East / Priority 1 West fallback",
                        false,
                        cx,
                    )),
            )
            .child(
                div()
                    .w_full()
                    .flex()
                    .flex_row()
                    .gap_3()
                    .child(self.render_agent_card(
                        Agent::DcSensor,
                        "Priority 0 · 12V DC (filtered out by 230V bank)",
                        false,
                        cx,
                    ))
                    .child(self.render_agent_card(
                        Agent::Factory,
                        if self.world.factory_feeder_mains_up {
                            "Independent Mains feeder: UP"
                        } else {
                            "Independent Mains feeder: DOWN"
                        },
                        false,
                        cx,
                    ))
                    .child(self.render_auditor_card(cx)),
            )
    }

    fn render_ui_agent_card(&self, cx: &mut Context<Self>) -> Div {
        let keys = self
            .snapshot
            .by_agent
            .get(&Agent::UiConsole)
            .cloned()
            .unwrap_or_default();

        div()
            .flex_1()
            .min_w(px(0.0))
            .p_3()
            .rounded_lg()
            .bg(rgba(0x0c1e_26ff))
            .border_2()
            .border_color(rgb(ACCENT_CYAN))
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .gap_2()
                    .child(
                        div()
                            .text_sm()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(ACCENT_CYAN))
                            .child("Agent::UiConsole (This App)"),
                    )
                    .child(badge("OWN SUBGRAPH", rgba(0x22d3_ee28), rgb(ACCENT_CYAN))),
            )
            .child(
                div()
                    .text_xs()
                    .text_color(rgb(TEXT_SECONDARY))
                    .child(format!(
                        "Observes {}/{} promises via can_observe · {} behind opaque walls · {} out of scope",
                        self.snapshot.observed_by_ui,
                        self.snapshot.total_promises,
                        self.snapshot.hidden_by_wall,
                        self.snapshot.hidden_by_scope
                    )),
            )
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap_1()
                    .when(keys.is_empty(), |el| {
                        el.child(
                            div()
                                .px_2()
                                .py_1()
                                .rounded_md()
                                .bg(rgb(BG_CARD))
                                .text_xs()
                                .text_color(rgb(TEXT_MUTED))
                                .child("Passive observer mode (0 outgoing `+` proposals). Emit proposals from the right panel!"),
                        )
                    })
                    .children(keys.into_iter().filter_map(|k| {
                        let card = self.snapshot.cards.get(&k)?;
                        let status_tag = match k {
                            PromiseKey::UiShedHospital => Some(self.snapshot.shed_status),
                            PromiseKey::UiClinicStrict => Some(self.snapshot.strict_status),
                            PromiseKey::UiBankReserve => Some(self.snapshot.reserve_status),
                            _ => None,
                        };
                        Some(Self::render_promise_chip(card, status_tag, cx))
                    })),
            )
    }

    fn render_superagent_bank(
        &self,
        bank: Agent,
        cells: &[Agent],
        is_opaque: bool,
        dir: &crate::ui_agent::DirectorySummary,
        cx: &mut Context<Self>,
    ) -> Div {
        let surface_keys = self
            .snapshot
            .by_agent
            .get(&bank)
            .cloned()
            .unwrap_or_default();

        let (wall_border, wall_bg, wall_badge_text, wall_badge_color) = if is_opaque {
            (
                rgb(ACCENT_AMBER),
                rgba(0x1a16_0eff),
                "OPAQUE EVENT HORIZON",
                rgb(ACCENT_AMBER),
            )
        } else {
            (
                rgb(ACCENT_ROSE),
                rgba(0x2112_16ff),
                "TRANSPARENT (WALL OPEN)",
                rgb(ACCENT_ROSE),
            )
        };

        let mut container =
            div()
                .flex_1()
                .min_w(px(0.0))
                .p_3()
                .rounded_lg()
                .bg(wall_bg)
                .border_2()
                .border_dashed()
                .border_color(wall_border)
                .flex()
                .flex_col()
                .gap_2()
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .gap_2()
                        .child(
                            div()
                                .text_sm()
                                .font_weight(FontWeight::BOLD)
                                .text_color(rgb(TEXT_PRIMARY))
                                .child(bank.title()),
                        )
                        .child(badge(wall_badge_text, rgba(0x0000_0044), wall_badge_color)),
                )
                .child(
                    div()
                        .text_xs()
                        .text_color(rgb(TEXT_SECONDARY))
                        .child(format!(
                            "directory_of: {} interior agents ({} promises) · {} surface promises",
                            dir.interior_agents, dir.interior_promises, dir.surface_promises
                        )),
                )
                // Surface promises
                .child(
                    div()
                        .text_xs()
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(rgb(TEXT_MUTED))
                        .child("SURFACE PROMISES (EXTERNAL INTERFACE)"),
                )
                .child(div().flex().flex_col().gap_1().children(
                    surface_keys.into_iter().filter_map(|k| {
                        let card = self.snapshot.cards.get(&k)?;
                        Some(Self::render_promise_chip(card, None, cx))
                    }),
                ));

        // Interior chamber section: strictly obeys `can_observe(UiConsole, cell)`!
        if is_opaque && !self.xray_enabled {
            container = container.child(
                div()
                    .mt_1()
                    .p_3()
                    .rounded_md()
                    .bg(rgb(BG_CANVAS))
                    .border_1()
                    .border_dashed()
                    .border_color(rgb(ACCENT_AMBER))
                    .flex()
                    .flex_col()
                    .gap_1()
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(ACCENT_AMBER))
                            .child(format!(
                                "SEALED INTERIOR ({} sub-agents hidden from UiConsole)",
                                cells.len()
                            )),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_MUTED))
                            .child("`can_observe(ui_console, interior) == false` — this UI agent cannot pierce an opaque boundary!"),
                    )
                    .child(
                        div()
                            .pt_1()
                            .child(
                                small_nav_btn(
                                    ("open-xray", bank.index()),
                                    "Inspect via directory_of X-Ray",
                                )
                                .on_click(cx.listener(|this, _, _, cx| {
                                    this.xray_enabled = true;
                                    this.recompute(cx);
                                })),
                            ),
                    ),
            );
        } else {
            let mut cell_chips = Vec::new();
            for &cell in cells {
                if let Some(cell_keys) = self.snapshot.by_agent.get(&cell) {
                    for &k in cell_keys {
                        if let Some(card) = self.snapshot.cards.get(&k) {
                            cell_chips.push(Self::render_promise_chip(card, None, cx));
                        }
                    }
                }
            }
            let interior_box = div()
                .mt_1()
                .p_2()
                .rounded_md()
                .bg(rgb(BG_CANVAS))
                .border_1()
                .border_dashed()
                .border_color(if is_opaque {
                    rgb(ACCENT_VIOLET)
                } else {
                    rgb(ACCENT_ROSE)
                })
                .flex()
                .flex_col()
                .gap_1()
                .child(
                    div()
                        .text_xs()
                        .font_weight(FontWeight::BOLD)
                        .text_color(if is_opaque {
                            rgb(ACCENT_VIOLET)
                        } else {
                            rgb(ACCENT_ROSE)
                        })
                        .child(if is_opaque {
                            "META-DIRECTORY X-RAY (directory_of) · UI RUNTIME STILL BLIND"
                        } else {
                            "INTERIOR CELLS EXPOSED (can_observe == true · PIERCING UNLOCKED)"
                        }),
                )
                .children(cell_chips);
            container = container.child(interior_box);
        }

        container
    }

    fn render_agent_card(
        &self,
        agent: Agent,
        subtitle: &str,
        accent_cyan: bool,
        cx: &mut Context<Self>,
    ) -> Div {
        let keys = self
            .snapshot
            .by_agent
            .get(&agent)
            .cloned()
            .unwrap_or_default();

        div()
            .flex_1()
            .min_w(px(0.0))
            .p_3()
            .rounded_lg()
            .bg(rgb(BG_CARD))
            .border_1()
            .border_color(if accent_cyan {
                rgb(ACCENT_CYAN)
            } else {
                rgb(BORDER_SUBTLE)
            })
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap(px(2.0))
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap_2()
                            .child(
                                div()
                                    .text_sm()
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(rgb(TEXT_PRIMARY))
                                    .child(agent.title()),
                            )
                            .when_some(self.observed_load_badge(agent), |el, (txt, col)| {
                                el.child(badge(txt, col.opacity(0.18), col))
                            }),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_MUTED))
                            .child(subtitle.to_owned()),
                    ),
            )
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap_1()
                    .children(keys.into_iter().filter_map(|k| {
                        let card = self.snapshot.cards.get(&k)?;
                        Some(Self::render_promise_chip(card, None, cx))
                    })),
            )
    }

    fn render_auditor_card(&self, cx: &mut Context<Self>) -> Div {
        let keys = self
            .snapshot
            .by_agent
            .get(&Agent::SiteAuditor)
            .cloned()
            .unwrap_or_default();

        div()
            .flex_1()
            .min_w(px(0.0))
            .p_3()
            .rounded_lg()
            .bg(rgb(BG_CARD))
            .border_1()
            .border_color(rgb(BORDER_SUBTLE))
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap(px(2.0))
                    .child(
                        div()
                            .text_sm()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(TEXT_PRIMARY))
                            .child(Agent::SiteAuditor.title()),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_MUTED))
                            .child("Silent listener in `scope \\ target` of power grants"),
                    ),
            )
            .child(
                div()
                    .px_2()
                    .py_1()
                    .rounded_md()
                    .bg(rgba(0x38bd_f816))
                    .border_1()
                    .border_color(rgba(0x38bd_f844))
                    .text_xs()
                    .text_color(rgb(ACCENT_SKY))
                    .child(format!(
                        "Passively witnessed: {}W of active AC grants",
                        self.snapshot.metrics.auditor_witnessed_watts
                    )),
            )
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap_1()
                    .when(keys.is_empty(), |el| {
                        el.child(
                            div()
                                .text_xs()
                                .text_color(rgb(TEXT_MUTED))
                                .child("No active hijack probe (enable on right to test Law I-d)."),
                        )
                    })
                    .children(keys.into_iter().filter_map(|k| {
                        let card = self.snapshot.cards.get(&k)?;
                        Some(Self::render_promise_chip(card, None, cx))
                    })),
            )
    }

    fn render_promise_chip(
        card: &PromiseCardView,
        proposal_status: Option<ProposalStatus>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let key = card.key;
        let (border_col, bg_col, cone_tag): (Hsla, Hsla, Option<(&'static str, Hsla)>) =
            match card.cone {
                ConeRelation::Selected => (
                    rgb(TEXT_PRIMARY).into(),
                    rgba(0x2836_52ff).into(),
                    Some(("SEL", rgb(TEXT_PRIMARY).into())),
                ),
                ConeRelation::ReverseCause => (
                    rgb(ACCENT_AMBER).into(),
                    rgba(0x261d_0eff).into(),
                    Some(("J⁻", rgb(ACCENT_AMBER).into())),
                ),
                ConeRelation::ForwardEffect => (
                    rgb(ACCENT_VIOLET).into(),
                    rgba(0x2115_30ff).into(),
                    Some(("J⁺", rgb(ACCENT_VIOLET).into())),
                ),
                ConeRelation::Outside | ConeRelation::NoneSelected => {
                    (rgb(BORDER_SUBTLE).into(), rgb(BG_CHIP).into(), None)
                }
            };

        let (status_text, status_color) = match &card.visibility {
            EpistemicView::Observed {
                active,
                value_badge,
            } => {
                if let Some(ProposalStatus::UnacceptedOffer) = proposal_status {
                    (String::from("UNACCEPTED (Law I-c)"), rgb(ACCENT_AMBER))
                } else if let Some(ProposalStatus::BilaterallyBound) = proposal_status {
                    (format!("BOUND · {value_badge}"), rgb(ACCENT_EMERALD))
                } else if *active {
                    let col = if key == PromiseKey::ClinicDiesel {
                        rgb(ACCENT_AMBER)
                    } else if key == PromiseKey::HospitalPierceCell1 {
                        rgb(ACCENT_ROSE)
                    } else {
                        rgb(ACCENT_EMERALD)
                    };
                    (value_badge.clone(), col)
                } else {
                    let col = if matches!(
                        key,
                        PromiseKey::HospitalPierceCell1 | PromiseKey::AuditorHijack
                    ) {
                        rgb(ACCENT_ROSE)
                    } else {
                        rgb(TEXT_MUTED)
                    };
                    (value_badge.clone(), col)
                }
            }
            EpistemicView::BehindOpaqueWall {
                xray_active,
                xray_badge,
                ..
            } => {
                if let (Some(active), Some(badge_txt)) = (xray_active, xray_badge) {
                    (
                        format!("X-RAY: {badge_txt}"),
                        if *active {
                            rgb(ACCENT_VIOLET)
                        } else {
                            rgb(TEXT_MUTED)
                        },
                    )
                } else {
                    (String::from("SEALED"), rgb(ACCENT_AMBER))
                }
            }
            EpistemicView::OutOfScope => (String::from("OUT OF SCOPE"), rgb(TEXT_MUTED)),
        };

        let (pol_str, pol_fill, pol_text) = match card.polarity {
            Polarity::Plus => ("+", rgba(0x34d3_9928), rgb(ACCENT_EMERALD)),
            Polarity::Minus => ("-", rgba(0x38bd_f828), rgb(ACCENT_SKY)),
        };

        let mut chip = div()
            .id(("promise-chip", key.index()))
            .px_2()
            .py(px(5.0))
            .rounded_md()
            .cursor_pointer()
            .bg(bg_col)
            .border_1()
            .border_color(border_col)
            .hover(|s| s.bg(rgb(BG_CHIP_HOVER)))
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap_2()
            .when(card.cone == ConeRelation::Outside, |el| el.opacity(0.58))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .child(
                        div()
                            .w(px(16.0))
                            .h(px(16.0))
                            .rounded_sm()
                            .bg(pol_fill)
                            .flex()
                            .items_center()
                            .justify_center()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(pol_text)
                            .child(pol_str),
                    )
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(rgb(TEXT_PRIMARY))
                            .child(key.short_name()),
                    ),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(5.0))
                    .when_some(cone_tag, |el, (tag, col)| {
                        el.child(
                            div()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded_sm()
                                .bg(rgba(0x0000_0055))
                                .text_xs()
                                .font_weight(FontWeight::BOLD)
                                .text_color(col)
                                .child(tag),
                        )
                    })
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(status_color)
                            .child(status_text),
                    ),
            )
            .on_click(cx.listener(move |this, _, _, cx| {
                this.selected = if this.selected == Some(key) {
                    None
                } else {
                    Some(key)
                };
                this.recompute(cx);
            }));

        if card.cone == ConeRelation::Selected {
            chip = chip.border_2();
        }
        chip
    }

    // ========================================================================
    // Right Rail: UI-Agent Proposals, World Controls, Causal & Lint Inspector
    // ========================================================================

    fn render_right_rail(&self, cx: &mut Context<Self>) -> Stateful<Div> {
        div()
            .id("right-rail")
            .w(px(370.0))
            .h_full()
            .overflow_y_scroll()
            .bg(rgb(BG_PANEL))
            .border_l_1()
            .border_color(rgb(BORDER_SUBTLE))
            .p_3()
            .flex()
            .flex_col()
            .gap_3()
            .when_some(self.eval_error.clone(), |el, err| {
                el.child(
                    div()
                        .p_2()
                        .rounded_md()
                        .bg(rgba(0xfb71_8522))
                        .border_1()
                        .border_color(rgb(ACCENT_ROSE))
                        .text_xs()
                        .text_color(rgb(ACCENT_ROSE))
                        .child(err),
                )
            })
            .child(self.render_ui_proposals_panel(cx))
            .child(self.render_world_controls_panel(cx))
            .child(self.render_selected_inspector())
            .child(self.render_lint_and_sst_panel(cx))
    }

    fn render_ui_proposals_panel(&self, cx: &mut Context<Self>) -> Div {
        div()
            .p_3()
            .rounded_lg()
            .bg(rgb(BG_CARD))
            .border_1()
            .border_color(rgb(ACCENT_CYAN))
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap(px(2.0))
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(ACCENT_CYAN))
                            .child("1 · UI AGENT PROPOSALS (`+`) & PEER CONSENT (`-`)"),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_MUTED))
                            .child("Proposals are `+` offers by UiConsole. Peers ignore them without a `-` promise!"),
                    ),
            )
            // Hospital shed proposal + consent
            .child(Self::render_bilateral_row(
                "ui-prop-hosp",
                "UI `+`: Ask Hospital shed → 600W",
                self.proposals.shed_hospital_600w,
                "consent-hosp",
                "Hospital `-`: Accept UI",
                self.world.hospital_accepts_ui,
                self.snapshot.shed_status,
                cx.listener(|this, _, _, cx| {
                    this.proposals.shed_hospital_600w = !this.proposals.shed_hospital_600w;
                    this.recompute(cx);
                }),
                cx.listener(|this, _, _, cx| {
                    this.world.hospital_accepts_ui = !this.world.hospital_accepts_ui;
                    this.recompute(cx);
                }),
            ))
            // Clinic strict proposal + consent
            .child(Self::render_bilateral_row(
                "ui-prop-clinic",
                "UI `+`: Ask Clinic strict 800W",
                self.proposals.clinic_strict_800w,
                "consent-clinic",
                "Clinic `-`: Accept UI",
                self.world.clinic_accepts_ui,
                self.snapshot.strict_status,
                cx.listener(|this, _, _, cx| {
                    this.proposals.clinic_strict_800w = !this.proposals.clinic_strict_800w;
                    this.recompute(cx);
                }),
                cx.listener(|this, _, _, cx| {
                    this.world.clinic_accepts_ui = !this.world.clinic_accepts_ui;
                    this.recompute(cx);
                }),
            ))
            // Bank East reserve proposal + consent
            .child(Self::render_bilateral_row(
                "ui-prop-bank",
                "UI `+`: Ask BankEast min 3 cells",
                self.proposals.bank_east_reserve_3,
                "consent-bank",
                "BankEast `-`: Accept UI",
                self.world.bank_east_accepts_ui,
                self.snapshot.reserve_status,
                cx.listener(|this, _, _, cx| {
                    this.proposals.bank_east_reserve_3 = !this.proposals.bank_east_reserve_3;
                    this.recompute(cx);
                }),
                cx.listener(|this, _, _, cx| {
                    this.world.bank_east_accepts_ui = !this.world.bank_east_accepts_ui;
                    this.recompute(cx);
                }),
            ))
            // Scope decoupling switch
            .child(
                toggle_row(
                    "toggle-ui-scope",
                    "BankEast includes UiConsole in `scope`",
                    self.world.ui_in_bank_east_scope,
                    "VISIBLE",
                    "BLIND",
                    rgb(ACCENT_CYAN),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.ui_in_bank_east_scope = !this.world.ui_in_bank_east_scope;
                    this.recompute(cx);
                })),
            )
    }

    #[allow(clippy::too_many_arguments)]
    fn render_bilateral_row(
        prop_id: &'static str,
        prop_label: &'static str,
        prop_on: bool,
        consent_id: &'static str,
        consent_label: &'static str,
        consent_on: bool,
        status: ProposalStatus,
        on_prop: impl Fn(&gpui::ClickEvent, &mut Window, &mut gpui::App) + 'static,
        on_consent: impl Fn(&gpui::ClickEvent, &mut Window, &mut gpui::App) + 'static,
    ) -> Div {
        let (st_text, st_color) = match status {
            ProposalStatus::NotProposed => ("IDLE", rgb(TEXT_MUTED)),
            ProposalStatus::UnacceptedOffer => ("IGNORED · Law I-c", rgb(ACCENT_AMBER)),
            ProposalStatus::BilaterallyBound => ("BOUND · Bilateral", rgb(ACCENT_EMERALD)),
        };

        div()
            .p_2()
            .rounded_md()
            .bg(rgb(BG_PANEL))
            .border_1()
            .border_color(rgb(BORDER_SUBTLE))
            .flex()
            .flex_col()
            .gap(px(5.0))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .gap_2()
                    .child(
                        action_button(prop_id, prop_label, prop_on, rgb(ACCENT_CYAN))
                            .on_click(on_prop),
                    )
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(st_color)
                            .child(st_text),
                    ),
            )
            .child(
                toggle_row(
                    consent_id,
                    consent_label,
                    consent_on,
                    "ACCEPTING",
                    "REFUSING",
                    rgb(ACCENT_SKY),
                )
                .on_click(on_consent),
            )
    }

    fn render_world_controls_panel(&self, cx: &mut Context<Self>) -> Div {
        div()
            .p_3()
            .rounded_lg()
            .bg(rgb(BG_CARD))
            .border_1()
            .border_color(rgb(BORDER_SUBTLE))
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .text_xs()
                    .font_weight(FontWeight::BOLD)
                    .text_color(rgb(TEXT_SECONDARY))
                    .child("2 · PHYSICAL WORLD SENSORS (α) & TOPOLOGY LAB"),
            )
            // Split-brain Mains assessments
            .child(
                toggle_row(
                    "mains-hosp",
                    "α(Hospital/Banks, Mains)",
                    self.world.hospital_feeder_mains_up,
                    "UP",
                    "OUTAGE",
                    rgb(ACCENT_EMERALD),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.hospital_feeder_mains_up = !this.world.hospital_feeder_mains_up;
                    this.recompute(cx);
                })),
            )
            .child(
                toggle_row(
                    "mains-factory",
                    "α(Factory, Mains) [Separate Feeder]",
                    self.world.factory_feeder_mains_up,
                    "UP",
                    "OUTAGE",
                    rgb(ACCENT_EMERALD),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.factory_feeder_mains_up = !this.world.factory_feeder_mains_up;
                    this.recompute(cx);
                })),
            )
            // Battery cells row
            .child(
                div()
                    .flex()
                    .flex_row()
                    .gap_1()
                    .child(
                        action_button(
                            "cell-e1",
                            if self.world.east_cell1_ok {
                                "E1: OK"
                            } else {
                                "E1: FAULT"
                            },
                            self.world.east_cell1_ok,
                            rgb(ACCENT_EMERALD),
                        )
                        .flex_1()
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.east_cell1_ok = !this.world.east_cell1_ok;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        action_button(
                            "cell-e2",
                            if self.world.east_cell2_ok {
                                "E2: OK"
                            } else {
                                "E2: FAULT"
                            },
                            self.world.east_cell2_ok,
                            rgb(ACCENT_EMERALD),
                        )
                        .flex_1()
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.east_cell2_ok = !this.world.east_cell2_ok;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        action_button(
                            "cell-e3",
                            if self.world.east_cell3_ok {
                                "E3: OK"
                            } else {
                                "E3: FAULT"
                            },
                            self.world.east_cell3_ok,
                            rgb(ACCENT_EMERALD),
                        )
                        .flex_1()
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.east_cell3_ok = !this.world.east_cell3_ok;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        action_button(
                            "cell-w1",
                            if self.world.west_cell1_ok {
                                "W1: OK"
                            } else {
                                "W1: FAULT"
                            },
                            self.world.west_cell1_ok,
                            rgb(ACCENT_SKY),
                        )
                        .flex_1()
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.west_cell1_ok = !this.world.west_cell1_ok;
                            this.recompute(cx);
                        })),
                    ),
            )
            // Cell rating toggle (800W vs 400W degraded)
            .child(
                toggle_row(
                    "cell-watts",
                    "BankEast Cell Rating",
                    self.world.east_cell_watts == 800,
                    "800W FULL",
                    "400W DEGRADED",
                    rgb(ACCENT_AMBER),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.east_cell_watts = if this.world.east_cell_watts == 800 {
                        400
                    } else {
                        800
                    };
                    this.recompute(cx);
                })),
            )
            // Boundary & Adversarial Lab
            .child(
                toggle_row(
                    "bank-opaque",
                    "BankEast Superagent Wall",
                    self.world.bank_east_opaque,
                    "OPAQUE",
                    "TRANSPARENT",
                    rgb(ACCENT_AMBER),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.bank_east_opaque = !this.world.bank_east_opaque;
                    this.recompute(cx);
                })),
            )
            .child(
                toggle_row(
                    "bug-complete-info",
                    "Inject Complete-Info Scope Bug",
                    self.world.inject_complete_info_bug,
                    "BUG ACTIVE",
                    "CLEAN",
                    rgb(ACCENT_ROSE),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.inject_complete_info_bug = !this.world.inject_complete_info_bug;
                    this.recompute(cx);
                })),
            )
            .child(
                toggle_row(
                    "probe-pierce",
                    "Adversarial: Hospital pierce_cell1 (48V)",
                    self.world.enable_pierce_cell1,
                    "PROBING",
                    "OFF",
                    rgb(ACCENT_ROSE),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.enable_pierce_cell1 = !this.world.enable_pierce_cell1;
                    this.recompute(cx);
                })),
            )
            .child(
                toggle_row(
                    "probe-hijack",
                    "Adversarial: SiteAuditor hijack (230V)",
                    self.world.enable_auditor_hijack,
                    "PROBING",
                    "OFF",
                    rgb(ACCENT_ROSE),
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.world.enable_auditor_hijack = !this.world.enable_auditor_hijack;
                    this.recompute(cx);
                })),
            )
    }

    fn render_selected_inspector(&self) -> Div {
        let mut box_el = div()
            .p_3()
            .rounded_lg()
            .bg(rgb(BG_CARD))
            .border_1()
            .border_color(rgb(BORDER_SUBTLE))
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .text_xs()
                    .font_weight(FontWeight::BOLD)
                    .text_color(rgb(TEXT_SECONDARY))
                    .child("3 · SELECTED PROMISE & CAUSAL CONE"),
            );

        let Some(sel_key) = self.snapshot.selected else {
            return box_el.child(
                div()
                    .text_xs()
                    .text_color(rgb(TEXT_MUTED))
                    .child("Click any promise chip in the topology to inspect its polarity, target, scope, visibility, and J⁻ / J⁺ light cones."),
            );
        };
        let Some(card) = self.snapshot.cards.get(&sel_key) else {
            return box_el;
        };

        let targets = join_agents(&card.target);
        let scopes = join_agents(&card.scope);
        let deps = join_keys(&card.direct_deps);
        let dependents = join_keys(&card.direct_dependents);

        let vis_label = match &card.visibility {
            EpistemicView::Observed { value_badge, .. } => {
                format!("can_observe(ui_console) = TRUE · {value_badge}")
            }
            EpistemicView::BehindOpaqueWall { wall, .. } => {
                format!(
                    "can_observe(ui_console) = FALSE (blocked by opaque {})",
                    wall.label()
                )
            }
            EpistemicView::OutOfScope => {
                String::from("can_observe(ui_console) = FALSE (not in scope)")
            }
        };

        box_el = box_el
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .gap_2()
                    .child(
                        div()
                            .text_sm()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(TEXT_PRIMARY))
                            .child(format!("{} {}", card.polarity, sel_key.short_name())),
                    )
                    .child(badge(
                        sel_key.payload_type(),
                        rgba(0x38bd_f820),
                        rgb(ACCENT_SKY),
                    )),
            )
            .child(
                div()
                    .text_xs()
                    .text_color(rgb(TEXT_SECONDARY))
                    .child(sel_key.description()),
            )
            .child(meta_line("Promiser", card.promiser.label()))
            .child(meta_line("Target (can bind)", &targets))
            .child(meta_line("Scope (can observe)", &scopes))
            .child(meta_line("UI Visibility", &vis_label))
            .child(meta_line("Direct deps (in)", &deps))
            .child(meta_line("Dependents (out)", &dependents))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .gap_2()
                    .pt_1()
                    .child(badge(
                        format!("J⁻ Causes: {}", self.snapshot.selected_j_minus_count),
                        rgba(0xfbbf_2422),
                        rgb(ACCENT_AMBER),
                    ))
                    .child(badge(
                        format!("J⁺ Effects: {}", self.snapshot.selected_j_plus_count),
                        rgba(0xc084_fc22),
                        rgb(ACCENT_VIOLET),
                    )),
            );

        box_el
    }

    fn render_lint_and_sst_panel(&self, cx: &mut Context<Self>) -> Div {
        let lint = &self.snapshot.lint_entries;
        let sst = &self.snapshot.sst;

        div()
            .p_3()
            .rounded_lg()
            .bg(rgb(BG_CARD))
            .border_1()
            .border_color(if lint.is_empty() {
                rgb(BORDER_SUBTLE)
            } else {
                rgb(ACCENT_ROSE)
            })
            .flex()
            .flex_col()
            .gap_2()
            .child(
                div()
                    .text_xs()
                    .font_weight(FontWeight::BOLD)
                    .text_color(if lint.is_empty() {
                        rgb(ACCENT_EMERALD)
                    } else {
                        rgb(ACCENT_ROSE)
                    })
                    .child(if lint.is_empty() {
                        "4 · graph.lint() — 0 ISSUES (COMPLETE INFORMATION VALID)"
                    } else {
                        "4 · graph.lint() — DIAGNOSTICS DETECTED"
                    }),
            )
            .when(!lint.is_empty(), |el| {
                el.children(lint.iter().enumerate().map(|(i, entry)| {
                    let rel = entry.related_key;
                    div()
                        .id(("lint-row", i))
                        .p_2()
                        .rounded_md()
                        .bg(rgba(0xfb71_8518))
                        .border_1()
                        .border_color(rgba(0xfb71_8555))
                        .cursor_pointer()
                        .flex()
                        .flex_col()
                        .gap(px(2.0))
                        .child(
                            div()
                                .text_xs()
                                .font_weight(FontWeight::BOLD)
                                .text_color(rgb(ACCENT_ROSE))
                                .child(entry.kind),
                        )
                        .child(
                            div()
                                .text_xs()
                                .text_color(rgb(TEXT_PRIMARY))
                                .child(entry.message.clone()),
                        )
                        .on_click(cx.listener(move |this, _, _, cx| {
                            if let Some(k) = rel {
                                this.selected = Some(k);
                                this.recompute(cx);
                            }
                        }))
                }))
            })
            .child(
                div()
                    .pt_2()
                    .border_t_1()
                    .border_color(rgb(BORDER_SUBTLE))
                    .flex()
                    .flex_col()
                    .gap(px(4.0))
                    .child(
                        div()
                            .text_xs()
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(ACCENT_VIOLET))
                            .child("SEMANTIC SPACETIME γ(3,4) PROJECTION"),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_SECONDARY))
                            .child(format!(
                                "Nodes: {} Thing(t) · {} Event(e) · {} Concept(c)",
                                sst.things, sst.events, sst.concepts
                            )),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(rgb(TEXT_SECONDARY))
                            .child(format!(
                                "Edges: {} +LeadsTo · {} +Contains · {} +Expresses",
                                sst.leads_to_edges, sst.contains_edges, sst.expresses_edges
                            )),
                    )
                    .child(div().text_xs().text_color(rgb(TEXT_MUTED)).child(format!(
                        "Causal Topology: {} sources · {} sinks · {} appointed hubs",
                        sst.causal_sources, sst.causal_sinks, sst.causal_hubs
                    ))),
            )
    }
    /// Computes a concise live power pill strictly from promises observed by `UiConsole`.
    fn observed_load_badge(&self, agent: Agent) -> Option<(String, Hsla)> {
        let is_observed = |k: PromiseKey| {
            matches!(
                self.snapshot.cards.get(&k).map(|c| &c.visibility),
                Some(EpistemicView::Observed { .. })
            )
        };
        let m = &self.snapshot.metrics;
        match agent {
            Agent::Hospital if is_observed(PromiseKey::HospitalDraw) => {
                let col: Hsla = if m.hospital_drawn_watts >= m.hospital_req_watts {
                    rgb(ACCENT_EMERALD).into()
                } else if m.hospital_drawn_watts > 0 {
                    rgb(ACCENT_AMBER).into()
                } else {
                    rgb(ACCENT_ROSE).into()
                };
                Some((
                    format!("{}/{}W", m.hospital_drawn_watts, m.hospital_req_watts),
                    col,
                ))
            }
            Agent::Clinic if is_observed(PromiseKey::ClinicDraw) => {
                if m.clinic_diesel_watts > 0 {
                    Some((
                        format!("DIESEL {}W", m.clinic_diesel_watts),
                        rgb(ACCENT_AMBER).into(),
                    ))
                } else if m.clinic_aux_watts > 0 {
                    Some((
                        format!("{}W + {}W AUX", m.clinic_drawn_watts, m.clinic_aux_watts),
                        rgb(ACCENT_SKY).into(),
                    ))
                } else {
                    let col: Hsla = if m.clinic_drawn_watts >= 800 {
                        rgb(ACCENT_EMERALD).into()
                    } else {
                        rgb(ACCENT_ROSE).into()
                    };
                    Some((format!("{}W", m.clinic_drawn_watts), col))
                }
            }
            Agent::Lab if is_observed(PromiseKey::LabDraw) => {
                let col: Hsla = if m.lab_drawn_watts >= 500 {
                    rgb(ACCENT_EMERALD).into()
                } else if m.lab_drawn_watts > 0 {
                    rgb(ACCENT_AMBER).into()
                } else {
                    rgb(ACCENT_ROSE).into()
                };
                Some((format!("{}W", m.lab_drawn_watts), col))
            }
            Agent::Factory if is_observed(PromiseKey::FactoryDraw) => {
                let col: Hsla = if m.factory_drawn_watts > 0 {
                    rgb(ACCENT_EMERALD).into()
                } else {
                    rgb(TEXT_MUTED).into()
                };
                Some((format!("{}W", m.factory_drawn_watts), col))
            }
            _ => None,
        }
    }
}

impl Render for MicrogridStudio {
    fn render(&mut self, _window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        div()
            .id("microgrid-studio-root")
            .track_focus(&self.focus_handle)
            .on_action(cx.listener(|this, _: &NextChapter, _, cx| {
                this.step_chapter(true, cx);
            }))
            .on_action(cx.listener(|this, _: &PrevChapter, _, cx| {
                this.step_chapter(false, cx);
            }))
            .on_action(cx.listener(|this, _: &ToggleXray, _, cx| {
                this.xray_enabled = !this.xray_enabled;
                this.recompute(cx);
            }))
            .on_action(cx.listener(|this, _: &ResetChapter, _, cx| {
                let ch = this.chapter;
                this.load_chapter(ch, cx);
            }))
            .on_action(cx.listener(|this, _: &ClearSelection, _, cx| {
                this.selected = None;
                this.recompute(cx);
            }))
            .on_action(|_: &CloseWindow, window, _| {
                window.remove_window();
            })
            .size_full()
            .font_family("IBM Plex Sans")
            .bg(rgb(BG_CANVAS))
            .text_color(rgb(TEXT_PRIMARY))
            .flex()
            .flex_col()
            .child(self.render_header(cx))
            .child(
                div()
                    .flex_1()
                    .min_h(px(0.0))
                    .w_full()
                    .flex()
                    .flex_row()
                    .child(self.render_tutorial_rail(cx))
                    .child(self.render_topology_canvas(cx))
                    .child(self.render_right_rail(cx)),
            )
    }
}

// ============================================================================
// Reusable Stateless UI Primitives
// ============================================================================

fn section_label(text: &'static str) -> Div {
    div()
        .text_xs()
        .font_weight(FontWeight::BOLD)
        .text_color(rgb(TEXT_MUTED))
        .child(text)
}

fn badge(text: impl Into<SharedString>, bg: impl Into<Hsla>, fg: impl Into<Hsla>) -> Div {
    div()
        .px(px(6.0))
        .py(px(2.0))
        .rounded_sm()
        .bg(bg.into())
        .text_xs()
        .font_weight(FontWeight::SEMIBOLD)
        .text_color(fg.into())
        .child(text.into())
}

fn kpi_pill(label: &'static str, value: String, value_color: impl Into<Hsla>) -> Div {
    div()
        .px_2()
        .py(px(4.0))
        .rounded_md()
        .bg(rgb(BG_CARD))
        .border_1()
        .border_color(rgb(BORDER_SUBTLE))
        .flex()
        .flex_row()
        .items_center()
        .gap(px(6.0))
        .child(div().text_xs().text_color(rgb(TEXT_MUTED)).child(label))
        .child(
            div()
                .text_xs()
                .font_weight(FontWeight::BOLD)
                .text_color(value_color.into())
                .child(value),
        )
}

fn action_button(
    id: impl Into<gpui::ElementId>,
    label: impl Into<SharedString>,
    active: bool,
    accent: impl Into<Hsla>,
) -> Stateful<Div> {
    let accent = accent.into();
    div()
        .id(id)
        .px_2()
        .py(px(5.0))
        .rounded_md()
        .cursor_pointer()
        .border_1()
        .border_color(if active {
            accent
        } else {
            rgb(BORDER_STRONG).into()
        })
        .bg(if active {
            accent.opacity(0.18)
        } else {
            rgb(BG_CHIP).into()
        })
        .hover(|s| s.bg(rgb(BG_CHIP_HOVER)))
        .flex()
        .items_center()
        .justify_center()
        .text_xs()
        .font_weight(FontWeight::SEMIBOLD)
        .text_color(if active {
            accent
        } else {
            rgb(TEXT_PRIMARY).into()
        })
        .child(label.into())
}

fn small_nav_btn(id: impl Into<gpui::ElementId>, label: &'static str) -> Stateful<Div> {
    div()
        .id(id)
        .px_2()
        .py(px(3.0))
        .rounded_sm()
        .cursor_pointer()
        .bg(rgb(BG_CHIP))
        .border_1()
        .border_color(rgb(BORDER_STRONG))
        .hover(|s| s.bg(rgb(BG_CHIP_HOVER)))
        .text_xs()
        .font_weight(FontWeight::MEDIUM)
        .text_color(rgb(TEXT_PRIMARY))
        .child(label)
}

fn toggle_row(
    id: &'static str,
    label: &'static str,
    is_on: bool,
    on_text: &'static str,
    off_text: &'static str,
    accent: impl Into<Hsla>,
) -> Stateful<Div> {
    let accent = accent.into();
    div()
        .id(id)
        .px_2()
        .py(px(6.0))
        .rounded_md()
        .cursor_pointer()
        .bg(rgb(BG_CHIP))
        .border_1()
        .border_color(if is_on {
            accent.opacity(0.6)
        } else {
            rgb(BORDER_SUBTLE).into()
        })
        .hover(|s| s.bg(rgb(BG_CHIP_HOVER)))
        .flex()
        .flex_row()
        .items_center()
        .justify_between()
        .gap_2()
        .child(div().text_xs().text_color(rgb(TEXT_PRIMARY)).child(label))
        .child(
            div()
                .px(px(6.0))
                .py(px(2.0))
                .rounded_sm()
                .bg(if is_on {
                    accent.opacity(0.22)
                } else {
                    rgba(0x0000_0044).into()
                })
                .text_xs()
                .font_weight(FontWeight::BOLD)
                .text_color(if is_on {
                    accent
                } else {
                    rgb(TEXT_MUTED).into()
                })
                .child(if is_on { on_text } else { off_text }),
        )
}

fn meta_line(key: &'static str, value: &str) -> Div {
    div()
        .flex()
        .flex_row()
        .items_start()
        .gap_2()
        .child(
            div()
                .w(px(110.0))
                .flex_shrink_0()
                .text_xs()
                .text_color(rgb(TEXT_MUTED))
                .child(key),
        )
        .child(
            div()
                .flex_1()
                .text_xs()
                .text_color(rgb(TEXT_PRIMARY))
                .child(value.to_owned()),
        )
}

fn join_agents(agents: &[Agent]) -> String {
    if agents.is_empty() {
        return String::from("∅");
    }
    agents
        .iter()
        .map(|a| a.label())
        .collect::<Vec<_>>()
        .join(", ")
}

fn join_keys(keys: &[PromiseKey]) -> String {
    if keys.is_empty() {
        return String::from("none");
    }
    keys.iter()
        .map(|k| k.short_name())
        .collect::<Vec<_>>()
        .join(", ")
}
