//! Minimalist Zed-inspired step-by-step interactive GPUI experience for `baugr` v0.8.0.
//!
//! Strictly observes Promise Theory boundaries:
//! - Every displayed datum comes from `UiSnapshot` filtered through
//!   `graph.can_observe(&Agent::UiConsole, id)`.
//! - Every UI proposal is emitted as `Agent::UiConsole`'s own `+` promise and merged via
//!   `graph.merge(...)`.
//! - The deep formal inspector (`Promise`, `Lint & SST`, `UI Agent`) stays tucked inside an
//!   optional collapsible right drawer (closed by default; press `i` or click `Inspect`).

use baugr::Polarity;
use gpui::{
    Context, Div, FocusHandle, FontWeight, Hsla, Stateful, Window, actions, div, prelude::*, px,
    rgb,
};

use crate::bridge::{
    BridgeCommand, install_message_listener, notify_host_step, read_startup_config,
};
use crate::diagram::{
    Wire, ZED_AMBER, ZED_BG, ZED_BLUE, ZED_BORDER, ZED_BORDER_STRONG, ZED_CHROME, ZED_GREEN,
    ZED_PANEL, ZED_PURPLE, ZED_RED, ZED_SURFACE, ZED_SURFACE_HOVER, ZED_TEXT, ZED_TEXT_MUTED,
    ZED_TEXT_SUBTLE, cone_tag, ghost_button, math_sym, power_bar, primary_button, sup_symbol,
    switch_pill, tag, wire_label, wires_layer,
};
use crate::grid::{Agent, PromiseKey, WorldConfig};
use crate::tutorial::ChapterId;
use crate::ui_agent::{
    ConeRelation, EpistemicView, ProposalStatus, UiProposals, UiSnapshot, evaluate_world,
};

actions!(
    baugr_demo,
    [
        NextChapter,
        PrevChapter,
        ToggleInspector,
        ToggleXray,
        ResetChapter,
        ClearSelection,
        CloseWindow
    ]
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InspectorTab {
    Promise,
    LintAndSst,
    UiAgent,
}

pub struct MicrogridStudio {
    focus_handle: FocusHandle,
    embedded: bool,
    chapter: ChapterId,
    world: WorldConfig,
    proposals: UiProposals,
    selected: Option<PromiseKey>,
    xray_enabled: bool,
    inspector_open: bool,
    inspector_tab: InspectorTab,
    snapshot: UiSnapshot,
    eval_error: Option<String>,
}

impl MicrogridStudio {
    #[must_use]
    pub fn new(window: &mut Window, cx: &mut Context<Self>) -> Self {
        let focus_handle = cx.focus_handle();
        focus_handle.focus(window, cx);
        let startup = read_startup_config();
        let chapter = startup.initial_step;
        let (world, proposals, selected, xray_enabled) =
            chapter.preset_named(startup.initial_preset.as_deref());
        let (snapshot, eval_error) = Self::compute(&world, proposals, selected, xray_enabled);

        if let Some(rx) = install_message_listener() {
            #[cfg(target_family = "wasm")]
            cx.spawn(async move |this, cx| {
                while let Ok(cmd) = rx.recv().await {
                    let _ = this.update(cx, |studio, cx| {
                        studio.apply_bridge_command(&cmd, cx);
                    });
                }
            })
            .detach();
            #[cfg(not(target_family = "wasm"))]
            let _ = rx;
        }

        Self {
            focus_handle,
            embedded: startup.embedded,
            chapter,
            world,
            proposals,
            selected,
            xray_enabled,
            inspector_open: false,
            inspector_tab: InspectorTab::Promise,
            snapshot,
            eval_error,
        }
    }

    #[cfg_attr(not(target_family = "wasm"), allow(dead_code))]
    fn apply_bridge_command(&mut self, cmd: &BridgeCommand, cx: &mut Context<Self>) {
        self.chapter = cmd.step;
        let (world, proposals, selected, xray_enabled) =
            cmd.step.preset_named(cmd.preset.as_deref());
        self.world = world;
        self.proposals = proposals;
        self.selected = selected;
        self.xray_enabled = xray_enabled;
        self.recompute(cx);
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
                                alice_offer_watts: 0,
                                bob_drawn_watts: 0,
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
        notify_host_step(chapter, false, self.embedded);
        self.recompute(cx);
    }

    fn step_chapter(&mut self, forward: bool, cx: &mut Context<Self>) {
        let idx = ChapterId::ALL
            .iter()
            .position(|&c| c == self.chapter)
            .unwrap_or(0);
        let next_idx = if forward {
            if idx.saturating_add(1) >= ChapterId::ALL.len() {
                0
            } else {
                idx.saturating_add(1)
            }
        } else {
            idx.saturating_sub(1)
        };
        if let Some(&next) = ChapterId::ALL.get(next_idx) {
            self.load_chapter(next, cx);
        }
    }

    fn select_and_inspect(&mut self, key: PromiseKey, open_drawer: bool, cx: &mut Context<Self>) {
        self.selected = Some(key);
        if open_drawer {
            self.inspector_open = true;
            self.inspector_tab = InspectorTab::Promise;
        }
        self.recompute(cx);
    }

    fn is_observed(&self, key: PromiseKey) -> bool {
        matches!(
            self.snapshot.cards.get(&key).map(|c| &c.visibility),
            Some(EpistemicView::Observed { .. })
        )
    }

    fn cone_of(&self, key: PromiseKey) -> ConeRelation {
        self.snapshot
            .cards
            .get(&key)
            .map_or(ConeRelation::NoneSelected, |c| c.cone)
    }

    // ========================================================================
    // Minimalist Zed Chrome Top Bar (44px)
    // ========================================================================

    fn render_top_bar(&self, cx: &mut Context<Self>) -> Div {
        let lint_n = self.snapshot.lint_entries.len();
        let inspect_label = if lint_n > 0 {
            format!("Inspect · {lint_n}")
        } else if self.inspector_open {
            String::from("Inspect ▾")
        } else {
            String::from("Inspect")
        };

        div()
            .w_full()
            .h(px(46.0))
            .px_4()
            .bg(rgb(ZED_CHROME))
            .border_b_1()
            .border_color(rgb(ZED_BORDER))
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap_3()
            // Left: optional standalone wordmark + compact step dots
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap_3()
                    .when(!self.embedded, |el| {
                        el.child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .gap(px(6.0))
                                .child(
                                    div()
                                        .text_size(px(14.0))
                                        .font_weight(FontWeight::BOLD)
                                        .text_color(rgb(ZED_TEXT))
                                        .child("baugr"),
                                )
                                .child(
                                    div()
                                        .text_size(px(11.0))
                                        .text_color(rgb(ZED_TEXT_SUBTLE))
                                        .child("v0.8"),
                                ),
                        )
                    })
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(4.0))
                            .children(ChapterId::ALL.into_iter().enumerate().map(|(ix, ch)| {
                                let active = ch == self.chapter;
                                let blue: Hsla = rgb(ZED_BLUE).into();
                                div()
                                    .id(("step-dot", ix))
                                    .px(px(if active { 9.0 } else { 7.0 }))
                                    .py(px(3.0))
                                    .rounded(px(5.0))
                                    .cursor_pointer()
                                    .border_1()
                                    .border_color(if active {
                                        blue.opacity(0.6)
                                    } else {
                                        gpui::transparent_black()
                                    })
                                    .bg(if active {
                                        blue.opacity(0.15)
                                    } else {
                                        gpui::transparent_black()
                                    })
                                    .hover(|s| s.bg(rgb(ZED_SURFACE)))
                                    .text_size(px(12.0))
                                    .font_weight(if active {
                                        FontWeight::SEMIBOLD
                                    } else {
                                        FontWeight::NORMAL
                                    })
                                    .text_color(if active {
                                        rgb(ZED_TEXT)
                                    } else {
                                        rgb(ZED_TEXT_SUBTLE)
                                    })
                                    .child(if active {
                                        format!("{} · {}", ch.number(), ch.short_title())
                                    } else {
                                        ch.number().to_owned()
                                    })
                                    .on_click(cx.listener(move |this, _, _, cx| {
                                        this.load_chapter(ch, cx);
                                    }))
                            })),
                    ),
            )
            // Right: Inspect drawer toggle + Paper link
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap_2()
                    .child(
                        ghost_button(
                            "top-inspect",
                            inspect_label,
                            self.inspector_open || lint_n > 0,
                            if lint_n > 0 {
                                rgb(ZED_RED)
                            } else {
                                rgb(ZED_BLUE)
                            },
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.inspector_open = !this.inspector_open;
                            if this.inspector_open && !this.snapshot.lint_entries.is_empty() {
                                this.inspector_tab = InspectorTab::LintAndSst;
                            }
                            cx.notify();
                        })),
                    )
                    .child(if self.embedded {
                        ghost_button("top-paper", "◂ Read in Paper", false, rgb(ZED_GREEN))
                            .on_click(cx.listener(|this, _, _, _| {
                                notify_host_step(this.chapter, true, true);
                            }))
                    } else {
                        ghost_button("top-paper", "Paper ↗", false, rgb(ZED_GREEN)).on_click(
                            cx.listener(|this, _, _, cx| {
                                #[cfg(target_family = "wasm")]
                                cx.open_url(&format!("../#step-{}", this.chapter.number()));
                                #[cfg(not(target_family = "wasm"))]
                                cx.open_url(&format!(
                                    "https://lw-54.github.io/baugr/#step-{}",
                                    this.chapter.number()
                                ));
                            }),
                        )
                    }),
            )
    }

    // ========================================================================
    // Center Experience Stage (Step Intro + Interactive Vector Diagram)
    // ========================================================================

    fn render_stage_area(&self, cx: &mut Context<Self>) -> Stateful<Div> {
        let (goal_hit, insight) = self.chapter.live_insight(&self.world, &self.snapshot);
        let hint_color: Hsla = if goal_hit {
            rgb(ZED_GREEN).into()
        } else {
            rgb(ZED_AMBER).into()
        };

        let diagram = match self.chapter {
            ChapterId::OnePromise => self.stage_01_atom(cx),
            ChapterId::BilateralBinding => self.stage_02_bilateral(cx),
            ChapterId::UiAsAgent => self.stage_1_autonomy(cx),
            ChapterId::SubjectiveAlpha => self.stage_3_subjective(cx),
            ChapterId::ConditionalLaw => self.stage_2_conditional(cx),
            ChapterId::OpaqueHorizons => self.stage_5_opaque(cx),
            ChapterId::TargetVsScope => self.stage_6_scope(cx),
            ChapterId::EmergentMicrogrid => self.stage_4_emergent(cx),
            ChapterId::CausalLightCones => self.stage_7_cones(cx),
            ChapterId::FreeSandbox => self.stage_8_sandbox(cx),
        };

        div()
            .id("stage-scroll")
            .flex_1()
            .min_w(px(0.0))
            .h_full()
            .overflow_scroll()
            .px_6()
            .py_5()
            .flex()
            .flex_col()
            .items_center()
            .gap_4()
            // Calm centered editorial header
            .child(
                div()
                    .w_full()
                    .max_w(px(720.0))
                    .flex()
                    .flex_col()
                    .items_center()
                    .gap_2()
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap_2()
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(rgb(ZED_BLUE))
                                    .child(format!("STEP {} OF 10", self.chapter.number())),
                            )
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(rgb(ZED_TEXT_SUBTLE))
                                    .child("·"),
                            )
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(rgb(ZED_TEXT_SUBTLE))
                                    .child(self.chapter.formal_law()),
                            ),
                    )
                    .child(
                        div()
                            .text_size(px(21.0))
                            .font_weight(FontWeight::BOLD)
                            .text_color(rgb(ZED_TEXT))
                            .text_center()
                            .child(self.chapter.headline()),
                    )
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .text_center()
                            .child(self.chapter.summary()),
                    )
                    // Single calm reactive cue strip
                    .child(
                        div()
                            .mt_1()
                            .px_3()
                            .py(px(7.0))
                            .rounded(px(6.0))
                            .bg(hint_color.opacity(0.10))
                            .border_1()
                            .border_color(hint_color.opacity(0.35))
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap_2()
                            .child(math_sym(if goal_hit { "✓" } else { "→" }, 12.0, hint_color))
                            .child(
                                div()
                                    .text_size(px(12.0))
                                    .text_color(rgb(ZED_TEXT))
                                    .child(insight),
                            ),
                    ),
            )
            .when_some(self.eval_error.clone(), |el, err| {
                el.child(
                    div()
                        .px_3()
                        .py_2()
                        .rounded(px(6.0))
                        .bg(Hsla::from(rgb(ZED_RED)).opacity(0.15))
                        .text_xs()
                        .text_color(rgb(ZED_RED))
                        .child(err),
                )
            })
            // The bespoke interactive visual diagram for this step!
            .child(diagram)
    }

    // ========================================================================
    // STEP 01 · Atom — Literally 1 Agent, 1 Promise (`Alice +230V -> Bob`)
    // ========================================================================

    fn stage_01_atom(&self, cx: &mut Context<Self>) -> Div {
        let on = self.world.alice_offers_power;
        let wire_color = if on {
            rgb(ZED_GREEN)
        } else {
            rgb(ZED_TEXT_SUBTLE)
        };
        let wire = if on {
            Wire::solid((300.0, 160.0), (490.0, 160.0), wire_color).with_width(2.6)
        } else {
            Wire::dotted((300.0, 160.0), (490.0, 160.0), wire_color)
        };

        stage_frame(780.0, 330.0)
            .child(wires_layer(vec![wire]))
            .child(wire_label(
                395.0,
                160.0,
                148.0,
                if self.snapshot.metrics.alice_offer_watts > 0 {
                    format!("+230V · {}W", self.snapshot.metrics.alice_offer_watts)
                } else {
                    String::from("no promise")
                },
                wire_color,
            ))
            // Left node: Alice (Promiser)
            .child(
                node_box(
                    "s01-alice",
                    40.0,
                    78.0,
                    260.0,
                    if on {
                        rgb(ZED_GREEN)
                    } else {
                        rgb(ZED_BORDER_STRONG)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::AliceOffer, false, cx);
                }))
                .child(node_header(
                    "Alice",
                    "Autonomous promiser",
                    Some((
                        if on { "+500 W" } else { "OFF" },
                        if on {
                            rgb(ZED_GREEN).into()
                        } else {
                            rgb(ZED_TEXT_SUBTLE).into()
                        },
                    )),
                ))
                .child(
                    div()
                        .text_size(px(12.0))
                        .text_color(rgb(ZED_TEXT_MUTED))
                        .child("Promises only her own 230V / 500W AC offer. Never commands Bob."),
                )
                .child(
                    switch_pill("s01-offer", "Offer +230V (500W)", on, rgb(ZED_GREEN)).on_click(
                        cx.listener(|this, _, _, cx| {
                            this.world.alice_offers_power = !this.world.alice_offers_power;
                            this.recompute(cx);
                        }),
                    ),
                ),
            )
            // Right node: Bob (Intended target, passive)
            .child(
                node_box("s01-bob", 490.0, 88.0, 250.0, rgb(ZED_BORDER_STRONG), false)
                    .child(node_header(
                        "Bob",
                        "Target agent (passive)",
                        Some(("0 W", rgb(ZED_TEXT_MUTED).into())),
                    ))
                    .child(
                        div()
                            .text_size(px(12.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .child(if on {
                                "Sees Alice's voluntary +230V (500W) offer in scope, yet draws 0W without accepting."
                            } else {
                                "No active offers addressed to Bob."
                            }),
                    ),
            )
            // Minimal γ(3,4) readout strip
            .child(
                div()
                    .absolute()
                    .left(px(40.0))
                    .top(px(268.0))
                    .w(px(700.0))
                    .flex()
                    .justify_center()
                    .child(
                        div()
                            .px_3()
                            .py(px(6.0))
                            .rounded(px(6.0))
                            .bg(rgb(ZED_CHROME))
                            .border_1()
                            .border_color(rgb(ZED_BORDER))
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap_2()
                            .child(math_sym("γ", 12.0, rgb(ZED_PURPLE)))
                            .child(
                                div()
                                    .text_size(px(12.0))
                                    .text_color(rgb(ZED_TEXT_MUTED))
                                    .child(format!(
                                        "(3,4) projection:  {} Thing  ·  {} Event  ·  {} Concept  ·  {} +L edges",
                                        self.snapshot.sst.things,
                                        self.snapshot.sst.events,
                                        self.snapshot.sst.concepts,
                                        self.snapshot.sst.leads_to_edges
                                    )),
                            ),
                    ),
            )
    }

    // ========================================================================
    // STEP 02 · Productive Failure: Imposition Fails (`+` Needs `−`)
    // ========================================================================

    fn stage_02_bilateral(&self, cx: &mut Context<Self>) -> Div {
        let offer_on = self.world.alice_offers_power;
        let accepted = self.world.bob_accepts_alice;
        let bound = self.snapshot.metrics.bob_drawn_watts > 0;

        let offer_color = if bound {
            rgb(ZED_GREEN)
        } else if offer_on {
            rgb(ZED_AMBER)
        } else {
            rgb(ZED_TEXT_SUBTLE)
        };
        let accept_color = if accepted {
            rgb(ZED_BLUE)
        } else {
            rgb(ZED_TEXT_SUBTLE)
        };

        let w_offer = if bound {
            Wire::solid((290.0, 128.0), (490.0, 128.0), offer_color).with_width(2.6)
        } else if offer_on {
            Wire::dashed((290.0, 128.0), (490.0, 128.0), offer_color)
        } else {
            Wire::dotted((290.0, 128.0), (490.0, 128.0), offer_color)
        };
        let w_accept = if bound {
            Wire::solid((490.0, 194.0), (290.0, 194.0), accept_color).with_width(2.4)
        } else if accepted {
            Wire::dashed((490.0, 194.0), (290.0, 194.0), accept_color)
        } else {
            Wire::dotted((490.0, 194.0), (290.0, 194.0), accept_color)
        };

        let offer_txt = if bound {
            "+230V · 500W bound"
        } else if offer_on {
            "+500W imposition · 0W"
        } else {
            "no + offer"
        };
        let accept_txt = if bound {
            "− accept 230V (≤500W)"
        } else if accepted {
            "− waiting for + offer"
        } else {
            "no − acceptance"
        };

        stage_frame(780.0, 345.0)
            .child(wires_layer(vec![w_offer, w_accept]))
            .child(wire_label(390.0, 108.0, 168.0, offer_txt, offer_color))
            .child(wire_label(390.0, 214.0, 168.0, accept_txt, accept_color))
            // Alice
            .child(
                node_box(
                    "s02-alice",
                    30.0,
                    70.0,
                    260.0,
                    if offer_on {
                        rgb(ZED_GREEN)
                    } else {
                        rgb(ZED_BORDER_STRONG)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::AliceOffer, false, cx);
                }))
                .child(node_header(
                    "Alice",
                    "Donor (+ offer)",
                    Some((
                        if offer_on { "+500 W" } else { "OFF" },
                        if offer_on {
                            rgb(ZED_GREEN).into()
                        } else {
                            rgb(ZED_TEXT_SUBTLE).into()
                        },
                    )),
                ))
                .child(
                    div()
                        .text_size(px(12.0))
                        .text_color(rgb(ZED_TEXT_MUTED))
                        .child("Emits +AcPower(230V, 500W) targeting Bob."),
                )
                .child(
                    switch_pill("s02-offer", "Offer +230V (500W)", offer_on, rgb(ZED_GREEN))
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.alice_offers_power = !this.world.alice_offers_power;
                            this.recompute(cx);
                        })),
                ),
            )
            // Bob
            .child(
                node_box(
                    "s02-bob",
                    490.0,
                    64.0,
                    260.0,
                    if bound {
                        rgb(ZED_GREEN)
                    } else {
                        rgb(ZED_AMBER)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::BobAccept, false, cx);
                }))
                .child(node_header(
                    "Bob",
                    "Autonomous recipient",
                    Some((
                        if bound { "500 W" } else { "0 W" },
                        if bound {
                            rgb(ZED_GREEN).into()
                        } else {
                            rgb(ZED_AMBER).into()
                        },
                    )),
                ))
                .child(power_bar(
                    self.snapshot.metrics.bob_drawn_watts,
                    500,
                    rgb(ZED_GREEN),
                    226.0,
                ))
                .child(
                    switch_pill(
                        "s02-accept",
                        "Accept −230V (≤ 500W)",
                        accepted,
                        rgb(ZED_BLUE),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.bob_accepts_alice = !this.world.bob_accepts_alice;
                        this.recompute(cx);
                    })),
                ),
            )
            .child(
                div()
                    .absolute()
                    .left(px(40.0))
                    .top(px(282.0))
                    .w(px(700.0))
                    .flex()
                    .justify_center()
                    .child(
                        div()
                            .px_3()
                            .py(px(6.0))
                            .rounded(px(6.0))
                            .bg(rgb(ZED_CHROME))
                            .border_1()
                            .border_color(rgb(ZED_BORDER))
                            .text_size(px(12.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .child(format!(
                                "Graph:  {} promise(s)  ·  {} causal +L edge(s)  ·  Law I-c enforced by kernel",
                                self.snapshot.total_promises, self.snapshot.sst.leads_to_edges
                            )),
                    ),
            )
    }

    // ========================================================================
    // STEP 03 · The Twist: This UI Is Just an Agent (`UiConsole -> Hospital`)
    // ========================================================================

    fn stage_1_autonomy(&self, cx: &mut Context<Self>) -> Div {
        let bound = self.snapshot.shed_status == ProposalStatus::BilaterallyBound;
        let proposed = self.proposals.shed_hospital_600w;
        let accepted = self.world.hospital_accepts_ui;
        let m = &self.snapshot.metrics;

        let wire_color = if bound {
            rgb(ZED_GREEN)
        } else if proposed {
            rgb(ZED_AMBER)
        } else {
            rgb(ZED_TEXT_SUBTLE)
        };
        let w_offer = if bound {
            Wire::solid((290.0, 134.0), (490.0, 134.0), wire_color).with_width(2.6)
        } else if proposed {
            Wire::dashed((290.0, 134.0), (490.0, 134.0), wire_color)
        } else {
            Wire::dotted((290.0, 134.0), (490.0, 134.0), wire_color)
        };
        let w_accept = if bound {
            Wire::solid((490.0, 198.0), (290.0, 198.0), rgb(ZED_BLUE)).with_width(2.2)
        } else if accepted {
            Wire::dashed((490.0, 198.0), (290.0, 198.0), rgb(ZED_BLUE))
        } else {
            Wire::dotted((490.0, 198.0), (290.0, 198.0), rgb(ZED_TEXT_SUBTLE))
        };

        let wire_txt = if bound {
            "+ shed 600W bound"
        } else if proposed {
            "+ offer ignored · no −"
        } else {
            "no proposal"
        };
        let accept_txt = if bound {
            "− accept_ui active"
        } else if accepted {
            "− listening (idle)"
        } else {
            "no − consent"
        };

        stage_frame(780.0, 355.0)
            .child(wires_layer(vec![w_offer, w_accept]))
            .child(wire_label(390.0, 114.0, 166.0, wire_txt, wire_color))
            .child(wire_label(
                390.0,
                218.0,
                166.0,
                accept_txt,
                if accepted {
                    rgb(ZED_BLUE)
                } else {
                    rgb(ZED_TEXT_SUBTLE)
                },
            ))
            // Left node: UiConsole (this app!)
            .child(
                node_box("s1-ui", 30.0, 82.0, 260.0, rgb(ZED_BLUE), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::UiShedHospital, false, cx);
                    }))
                    .child(node_header(
                        "UiConsole",
                        "This app (autonomous agent)",
                        Some(("AGENT", rgb(ZED_BLUE).into())),
                    ))
                    .child(
                        div()
                            .text_size(px(12.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .child(
                                "Merged into the graph as its own peer. Can only emit `+` offers.",
                            ),
                    )
                    .child(
                        switch_pill(
                            "s1-propose",
                            "Offer +shed_hospital(600W)",
                            proposed,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.proposals.shed_hospital_600w = !this.proposals.shed_hospital_600w;
                            this.recompute(cx);
                        })),
                    ),
            )
            // Right node: Hospital ICU
            .child(
                node_box(
                    "s1-hosp",
                    490.0,
                    74.0,
                    260.0,
                    if bound {
                        rgb(ZED_GREEN)
                    } else {
                        rgb(ZED_BORDER_STRONG)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::HospitalReq, false, cx);
                }))
                .child(node_header(
                    "Hospital ICU",
                    "Priority 1 load",
                    Some((
                        if bound { "600 W" } else { "1000 W" },
                        if bound {
                            rgb(ZED_GREEN).into()
                        } else {
                            rgb(ZED_TEXT).into()
                        },
                    )),
                ))
                .child(
                    div()
                        .flex()
                        .flex_col()
                        .gap(px(5.0))
                        .child(power_bar(
                            m.hospital_req_watts,
                            1000,
                            if bound { rgb(ZED_GREEN) } else { rgb(ZED_BLUE) },
                            226.0,
                        ))
                        .child(
                            div()
                                .text_size(px(11.0))
                                .text_color(rgb(ZED_TEXT_SUBTLE))
                                .child(format!(
                                    "Requesting {}W · Drawing {}W from Bank East",
                                    m.hospital_req_watts, m.hospital_drawn_watts
                                )),
                        ),
                )
                .child(
                    switch_pill(
                        "s1-accept",
                        "Accept UI (− promise)",
                        self.world.hospital_accepts_ui,
                        rgb(ZED_GREEN),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.hospital_accepts_ui = !this.world.hospital_accepts_ui;
                        this.recompute(cx);
                    })),
                ),
            )
            // Quiet downstream cascade note at bottom
            .child(
                div()
                    .absolute()
                    .left(px(30.0))
                    .top(px(292.0))
                    .w(px(720.0))
                    .flex()
                    .justify_center()
                    .child(
                        div()
                            .px_3()
                            .py(px(6.0))
                            .rounded(px(6.0))
                            .bg(rgb(ZED_CHROME))
                            .border_1()
                            .border_color(rgb(ZED_BORDER))
                            .text_size(px(12.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .child(format!(
                                "Downstream ripple:  Clinic {}W  ·  Aux {}W  ·  {} promises in graph",
                                m.clinic_grant_watts, m.clinic_aux_watts, self.snapshot.total_promises
                            )),
                    ),
            )
    }

    // ========================================================================
    // STEP 2 · Conditional Promise Law (+b | -c) & Complete Information lint()
    // ========================================================================

    fn stage_2_conditional(&self, cx: &mut Context<Self>) -> Div {
        let mains_up = self.world.hospital_feeder_mains_up;
        let bug = self.world.inject_complete_info_bug;
        let m = &self.snapshot.metrics;

        let w1 = if mains_up {
            Wire::solid((235.0, 175.0), (325.0, 175.0), rgb(ZED_GREEN))
        } else {
            Wire::dashed((235.0, 175.0), (325.0, 175.0), rgb(ZED_RED))
        };
        let w2 = if m.hospital_grant_watts > 0 {
            Wire::solid(
                (605.0, 175.0),
                (685.0, 175.0),
                if bug { rgb(ZED_RED) } else { rgb(ZED_GREEN) },
            )
        } else {
            Wire::dotted((605.0, 175.0), (685.0, 175.0), rgb(ZED_TEXT_SUBTLE))
        };

        stage_frame(900.0, 360.0)
            .child(wires_layer(vec![w1, w2]))
            .child(wire_label(
                280.0,
                148.0,
                96.0,
                if mains_up { "+230V" } else { "outage" },
                if mains_up {
                    rgb(ZED_GREEN)
                } else {
                    rgb(ZED_RED)
                },
            ))
            .child(wire_label(
                645.0,
                148.0,
                96.0,
                if m.hospital_grant_watts > 0 {
                    format!("+{}W", m.hospital_grant_watts)
                } else {
                    String::from("standby")
                },
                if m.hospital_grant_watts > 0 {
                    rgb(ZED_GREEN)
                } else {
                    rgb(ZED_TEXT_SUBTLE)
                },
            ))
            // Mains
            .child(
                node_box(
                    "s2-mains",
                    35.0,
                    110.0,
                    200.0,
                    if mains_up {
                        rgb(ZED_GREEN)
                    } else {
                        rgb(ZED_RED)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::MainsSupply, false, cx);
                }))
                .child(node_header("Mains", "Utility AC 230V", None))
                .child(
                    switch_pill(
                        "s2-mains-sw",
                        if mains_up {
                            "Mains: LIVE"
                        } else {
                            "Mains: OUTAGE"
                        },
                        mains_up,
                        rgb(ZED_GREEN),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.hospital_feeder_mains_up = !this.world.hospital_feeder_mains_up;
                        this.recompute(cx);
                    })),
                ),
            )
            // Bank East (showing internal -sense_mains -> +grant_hospital)
            .child(
                node_box(
                    "s2-bank",
                    325.0,
                    68.0,
                    280.0,
                    if bug { rgb(ZED_RED) } else { rgb(ZED_BLUE) },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::EastGrantHospital, false, cx);
                }))
                .child(node_header(
                    "Bank East",
                    "Conditional promise (+b | -c)",
                    None,
                ))
                .child(
                    div()
                        .p_2()
                        .rounded(px(6.0))
                        .bg(rgb(ZED_CHROME))
                        .border_1()
                        .border_color(rgb(ZED_BORDER))
                        .flex()
                        .flex_col()
                        .gap(px(6.0))
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .child(tag("− sense_mains", rgb(ZED_BLUE)))
                                .child(
                                    div()
                                        .text_size(px(11.0))
                                        .text_color(if mains_up {
                                            rgb(ZED_GREEN)
                                        } else {
                                            rgb(ZED_AMBER)
                                        })
                                        .child(if mains_up { "MAINS LIVE" } else { "MAINS OUT" }),
                                ),
                        )
                        .child(
                            div()
                                .text_size(px(11.0))
                                .text_color(rgb(ZED_TEXT_SUBTLE))
                                .text_center()
                                .child("↓  conditions own offer"),
                        )
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .child(tag("+ grant_hospital", rgb(ZED_GREEN)))
                                .child(
                                    div()
                                        .text_size(px(11.0))
                                        .text_color(rgb(ZED_TEXT))
                                        .child(format!("{} W", m.hospital_grant_watts)),
                                ),
                        ),
                )
                .child(
                    switch_pill(
                        "s2-bug-sw",
                        "Hide -sense_mains from Hospital",
                        bug,
                        rgb(ZED_RED),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.inject_complete_info_bug = !this.world.inject_complete_info_bug;
                        this.recompute(cx);
                    })),
                ),
            )
            // Hospital
            .child(
                node_box(
                    "s2-hosp",
                    685.0,
                    108.0,
                    185.0,
                    rgb(ZED_BORDER_STRONG),
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::HospitalDraw, false, cx);
                }))
                .child(node_header("Hospital ICU", "Recipient", None))
                .child(power_bar(
                    m.hospital_drawn_watts,
                    1000,
                    rgb(ZED_GREEN),
                    152.0,
                ))
                .child(
                    div()
                        .text_size(px(12.0))
                        .text_color(rgb(ZED_TEXT))
                        .child(format!("Drawing {} W", m.hospital_drawn_watts)),
                ),
            )
            // Clickable lint diagnostic callout when bug is active
            .when(bug, |el| {
                el.child(
                    div()
                        .id("s2-lint-pill")
                        .absolute()
                        .left(px(275.0))
                        .top(px(302.0))
                        .w(px(380.0))
                        .px_3()
                        .py(px(7.0))
                        .rounded(px(6.0))
                        .cursor_pointer()
                        .bg(Hsla::from(rgb(ZED_RED)).opacity(0.14))
                        .border_1()
                        .border_color(Hsla::from(rgb(ZED_RED)).opacity(0.55))
                        .hover(|s| s.bg(Hsla::from(rgb(ZED_RED)).opacity(0.22)))
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .child(
                            div()
                                .text_size(px(12.0))
                                .font_weight(FontWeight::SEMIBOLD)
                                .text_color(rgb(ZED_RED))
                                .child("graph.lint(): IncompleteInformation"),
                        )
                        .child(
                            div()
                                .text_size(px(11.0))
                                .text_color(rgb(ZED_TEXT_MUTED))
                                .child("Inspect ▸"),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.inspector_open = true;
                            this.inspector_tab = InspectorTab::LintAndSst;
                            cx.notify();
                        })),
                )
            })
    }

    // ========================================================================
    // STEP 3 · Subjective Reality α(observer, p) — 1-to-2 Split Feeder
    // ========================================================================

    fn stage_3_subjective(&self, cx: &mut Context<Self>) -> Div {
        let h_up = self.world.hospital_feeder_mains_up;
        let f_up = self.world.factory_feeder_mains_up;
        let m = &self.snapshot.metrics;

        let w_top = if h_up {
            Wire::solid((240.0, 175.0), (575.0, 100.0), rgb(ZED_GREEN)).with_width(2.6)
        } else {
            Wire::dashed((240.0, 175.0), (575.0, 100.0), rgb(ZED_RED))
        };
        let w_bot = if f_up {
            Wire::solid((240.0, 185.0), (575.0, 265.0), rgb(ZED_GREEN)).with_width(2.6)
        } else {
            Wire::dashed((240.0, 185.0), (575.0, 265.0), rgb(ZED_RED))
        };

        stage_frame(900.0, 360.0)
            .child(wires_layer(vec![w_top, w_bot]))
            // Single shared Mains promise on left
            .child(
                node_box("s3-mains", 40.0, 125.0, 200.0, rgb(ZED_BLUE), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::MainsSupply, false, cx);
                    }))
                    .child(node_header(
                        "Utility Mains",
                        "Single +AcPower promise",
                        None,
                    ))
                    .child(tag("+ 5000 W @ 230V", rgb(ZED_GREEN)))
                    .child(
                        div()
                            .text_size(px(11.0))
                            .text_color(rgb(ZED_TEXT_SUBTLE))
                            .child("Assessed locally by each observer"),
                    ),
            )
            // Clickable Breaker 1 right on the top wire
            .child(
                div()
                    .absolute()
                    .left(px(315.0))
                    .top(px(86.0))
                    .w(px(195.0))
                    .child(
                        switch_pill(
                            "s3-brk-hosp",
                            if h_up {
                                "α(Hospital): UP"
                            } else {
                                "α(Hospital): OUTAGE"
                            },
                            h_up,
                            rgb(ZED_GREEN),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.hospital_feeder_mains_up =
                                !this.world.hospital_feeder_mains_up;
                            this.recompute(cx);
                        })),
                    ),
            )
            // Clickable Breaker 2 right on the bottom wire
            .child(
                div()
                    .absolute()
                    .left(px(315.0))
                    .top(px(236.0))
                    .w(px(195.0))
                    .child(
                        switch_pill(
                            "s3-brk-fac",
                            if f_up {
                                "α(Factory): UP"
                            } else {
                                "α(Factory): OUTAGE"
                            },
                            f_up,
                            rgb(ZED_GREEN),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.factory_feeder_mains_up =
                                !this.world.factory_feeder_mains_up;
                            this.recompute(cx);
                        })),
                    ),
            )
            // Top-right: Bank East + Hospital
            .child(
                node_box(
                    "s3-hosp",
                    575.0,
                    38.0,
                    285.0,
                    if h_up { rgb(ZED_GREEN) } else { rgb(ZED_AMBER) },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::EastSenseMains, false, cx);
                }))
                .child(node_header(
                    "Hospital Feeder",
                    if h_up {
                        "Assesses mains LIVE (α = true)"
                    } else {
                        "Assesses mains OUTAGE (α = false)"
                    },
                    None,
                ))
                .child(power_bar(
                    m.hospital_drawn_watts,
                    1000,
                    if h_up { rgb(ZED_GREEN) } else { rgb(ZED_RED) },
                    250.0,
                ))
                .child(
                    div()
                        .text_size(px(11.0))
                        .text_color(rgb(ZED_TEXT_MUTED))
                        .child(if h_up {
                            format!(
                                "Hospital draws {}W directly from Mains",
                                m.hospital_drawn_watts
                            )
                        } else {
                            String::from("0W from Mains — BankEast senses OUTAGE (needs backup!)")
                        }),
                ),
            )
            // Bottom-right: Factory
            .child(
                node_box(
                    "s3-fac",
                    575.0,
                    205.0,
                    285.0,
                    if f_up {
                        rgb(ZED_GREEN)
                    } else {
                        rgb(ZED_BORDER)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::FactoryDraw, false, cx);
                }))
                .child(node_header(
                    "Factory Neighbor",
                    "Independent feeder observer",
                    None,
                ))
                .child(power_bar(
                    m.factory_drawn_watts,
                    1500,
                    rgb(ZED_GREEN),
                    250.0,
                ))
                .child(
                    div()
                        .text_size(px(11.0))
                        .text_color(rgb(ZED_TEXT_MUTED))
                        .child(if f_up {
                            format!("Draws {}W directly from Mains", m.factory_drawn_watts)
                        } else {
                            String::from("0W — feeder down")
                        }),
                ),
            )
    }

    // ========================================================================
    // STEP 4 · Emergent Supply, Priority & Failover
    // ========================================================================

    fn stage_4_emergent(&self, cx: &mut Context<Self>) -> Div {
        let m = &self.snapshot.metrics;
        let east_total = self.east_available_watts();
        let strict_active = self.proposals.clinic_strict_800w && self.world.clinic_accepts_ui;

        let mut wires = vec![
            if m.hospital_grant_watts > 0 {
                Wire::solid((325.0, 100.0), (575.0, 56.0), rgb(ZED_GREEN))
            } else {
                Wire::dotted((325.0, 100.0), (575.0, 56.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.clinic_grant_watts > 0 {
                Wire::solid((325.0, 130.0), (575.0, 170.0), rgb(ZED_GREEN))
            } else {
                Wire::dotted((325.0, 130.0), (575.0, 170.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.clinic_aux_watts > 0 {
                Wire::solid((325.0, 290.0), (575.0, 200.0), rgb(ZED_BLUE))
            } else {
                Wire::dotted((325.0, 290.0), (575.0, 200.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.lab_east_watts > 0 {
                Wire::solid((325.0, 160.0), (575.0, 305.0), rgb(ZED_GREEN))
            } else if m.lab_west_watts > 0 {
                Wire::solid((325.0, 385.0), (575.0, 315.0), rgb(ZED_BLUE))
            } else {
                Wire::dotted((325.0, 385.0), (575.0, 315.0), rgb(ZED_TEXT_SUBTLE))
            },
            Wire::dotted((325.0, 180.0), (575.0, 398.0), rgb(ZED_TEXT_SUBTLE)),
        ];
        if m.lab_east_watts > 0 && m.lab_west_watts > 0 {
            wires.push(Wire::dotted((325.0, 385.0), (575.0, 315.0), rgb(ZED_BLUE)));
        }

        stage_frame(900.0, 445.0)
            .child(wires_layer(wires))
            // Bank East with direct cell & rating switches
            .child(
                node_box("s4-east", 25.0, 22.0, 300.0, rgb(ZED_AMBER), true)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::EastGrantHospital, false, cx);
                    }))
                    .child(node_header(
                        "Bank East (230V AC)",
                        "Emergent from 48V cells (min 2)",
                        Some((
                            if east_total >= 1600 {
                                "FULL"
                            } else {
                                "DEGRADED"
                            },
                            if east_total >= 1600 {
                                rgb(ZED_GREEN).into()
                            } else {
                                rgb(ZED_AMBER).into()
                            },
                        )),
                    ))
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .gap(px(6.0))
                            .child(
                                switch_pill(
                                    "s4-c1",
                                    "E1",
                                    self.world.east_cell1_ok,
                                    rgb(ZED_GREEN),
                                )
                                .flex_1()
                                .on_click(cx.listener(
                                    |this, _, _, cx| {
                                        this.world.east_cell1_ok = !this.world.east_cell1_ok;
                                        this.recompute(cx);
                                    },
                                )),
                            )
                            .child(
                                switch_pill(
                                    "s4-c2",
                                    "E2",
                                    self.world.east_cell2_ok,
                                    rgb(ZED_GREEN),
                                )
                                .flex_1()
                                .on_click(cx.listener(
                                    |this, _, _, cx| {
                                        this.world.east_cell2_ok = !this.world.east_cell2_ok;
                                        this.recompute(cx);
                                    },
                                )),
                            )
                            .child(
                                switch_pill(
                                    "s4-c3",
                                    "E3",
                                    self.world.east_cell3_ok,
                                    rgb(ZED_GREEN),
                                )
                                .flex_1()
                                .on_click(cx.listener(
                                    |this, _, _, cx| {
                                        this.world.east_cell3_ok = !this.world.east_cell3_ok;
                                        this.recompute(cx);
                                    },
                                )),
                            ),
                    )
                    .child(
                        switch_pill(
                            "s4-rating",
                            if self.world.east_cell_watts == 800 {
                                format!("Cell rating: 800W  ({east_total}W total)")
                            } else {
                                format!("Cell rating: 400W  ({east_total}W total)")
                            },
                            self.world.east_cell_watts == 800,
                            rgb(ZED_AMBER),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.east_cell_watts = if this.world.east_cell_watts == 800 {
                                400
                            } else {
                                800
                            };
                            this.recompute(cx);
                        })),
                    ),
            )
            // Aux Bus
            .child(
                node_box("s4-aux", 25.0, 250.0, 300.0, rgb(ZED_BORDER_STRONG), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::AuxSupply, false, cx);
                    }))
                    .child(node_header(
                        "Aux Bus",
                        "500W residual backup → Clinic",
                        Some((
                            if m.clinic_aux_watts > 0 {
                                "ACTIVE"
                            } else {
                                "IDLE"
                            },
                            if m.clinic_aux_watts > 0 {
                                rgb(ZED_BLUE).into()
                            } else {
                                rgb(ZED_TEXT_SUBTLE).into()
                            },
                        )),
                    )),
            )
            // Bank West
            .child(
                node_box("s4-west", 25.0, 345.0, 300.0, rgb(ZED_BORDER_STRONG), true)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::WestGrantLab, false, cx);
                    }))
                    .child(node_header(
                        "Bank West",
                        "600W fallback → Lab",
                        Some((
                            if m.lab_west_watts > 0 { "500W" } else { "OFF" },
                            if m.lab_west_watts > 0 {
                                rgb(ZED_BLUE).into()
                            } else {
                                rgb(ZED_TEXT_SUBTLE).into()
                            },
                        )),
                    )),
            )
            // Hospital (P1)
            .child(
                node_box("s4-hosp", 575.0, 15.0, 300.0, rgb(ZED_BORDER_STRONG), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::HospitalDraw, false, cx);
                    }))
                    .child(node_header(
                        "Hospital ICU",
                        "Priority 1 · wants 1000W",
                        Some((
                            if m.hospital_drawn_watts >= 1000 {
                                "1000W"
                            } else if m.hospital_drawn_watts > 0 {
                                "PARTIAL"
                            } else {
                                "0W"
                            },
                            if m.hospital_drawn_watts >= 1000 {
                                rgb(ZED_GREEN).into()
                            } else if m.hospital_drawn_watts > 0 {
                                rgb(ZED_AMBER).into()
                            } else {
                                rgb(ZED_RED).into()
                            },
                        )),
                    ))
                    .child(power_bar(
                        m.hospital_drawn_watts,
                        1000,
                        if m.hospital_drawn_watts >= 1000 {
                            rgb(ZED_GREEN)
                        } else {
                            rgb(ZED_AMBER)
                        },
                        266.0,
                    )),
            )
            // Clinic (P2 + Strict Mode toggle)
            .child(
                node_box(
                    "s4-clinic",
                    575.0,
                    112.0,
                    300.0,
                    if m.clinic_diesel_watts > 0 {
                        rgb(ZED_AMBER)
                    } else {
                        rgb(ZED_BORDER_STRONG)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::ClinicDiesel, false, cx);
                }))
                .child(node_header(
                    "Clinic",
                    if m.clinic_diesel_watts > 0 {
                        "Priority 2 · Local Diesel firing (800W)"
                    } else if m.clinic_aux_watts > 0 {
                        "Priority 2 · Partial bank + Aux deficit"
                    } else {
                        "Priority 2 · wants 800W"
                    },
                    None,
                ))
                .child(power_bar(
                    m.clinic_drawn_watts
                        .saturating_add(m.clinic_aux_watts)
                        .saturating_add(m.clinic_diesel_watts),
                    800,
                    if m.clinic_diesel_watts > 0 {
                        rgb(ZED_AMBER)
                    } else {
                        rgb(ZED_GREEN)
                    },
                    266.0,
                ))
                .child(
                    switch_pill(
                        "s4-strict",
                        "UI `+`: Clinic strict 800W (Diesel)",
                        strict_active,
                        rgb(ZED_AMBER),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.proposals.clinic_strict_800w = !this.proposals.clinic_strict_800w;
                        this.world.clinic_accepts_ui = true;
                        this.recompute(cx);
                    })),
                ),
            )
            // Lab (P3)
            .child(
                node_box("s4-lab", 575.0, 260.0, 300.0, rgb(ZED_BORDER_STRONG), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::LabDraw, false, cx);
                    }))
                    .child(node_header(
                        "Research Lab",
                        if m.lab_east_watts > 0 {
                            "Priority 3 · supplied by Bank East"
                        } else if m.lab_west_watts > 0 {
                            "Priority 3 · failed over to Bank West"
                        } else {
                            "Priority 3 · unpowered"
                        },
                        None,
                    ))
                    .child(power_bar(m.lab_drawn_watts, 500, rgb(ZED_BLUE), 266.0)),
            )
            // 12V Sensor (P0)
            .child(
                node_box("s4-dc", 575.0, 355.0, 300.0, rgb(ZED_BORDER), false)
                    .opacity(0.65)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::DcSensorReq, false, cx);
                    }))
                    .child(node_header(
                        "DC Sensor (P0 · 12V)",
                        "Ignored by 230V AC inverter",
                        Some((
                            &format!("{}W", m.dc_grant_watts),
                            rgb(ZED_TEXT_SUBTLE).into(),
                        )),
                    )),
            )
    }

    // ========================================================================
    // STEP 5 · Opaque Event Horizons (Law II)
    // ========================================================================

    fn stage_5_opaque(&self, cx: &mut Context<Self>) -> Div {
        let opaque = self.world.bank_east_opaque;
        let m = &self.snapshot.metrics;

        let w_surface = Wire::solid((465.0, 120.0), (615.0, 145.0), rgb(ZED_GREEN)).with_width(2.5);
        let w_pierce = if opaque {
            Wire::dashed((615.0, 225.0), (470.0, 225.0), rgb(ZED_RED)).with_blocked_mark()
        } else {
            Wire::solid((395.0, 225.0), (615.0, 225.0), rgb(ZED_RED)).with_width(2.6)
        };

        let mut bank_frame = div()
            .id("s5-bank-frame")
            .absolute()
            .left(px(35.0))
            .top(px(32.0))
            .w(px(430.0))
            .h(px(310.0))
            .p_4()
            .rounded(px(10.0))
            .bg(rgb(ZED_PANEL))
            .border_2()
            .border_dashed()
            .border_color(if opaque { rgb(ZED_AMBER) } else { rgb(ZED_RED) })
            .flex()
            .flex_col()
            .gap_3()
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .gap_2()
                    .child(
                        div()
                            .flex()
                            .flex_col()
                            .child(
                                div()
                                    .text_size(px(14.0))
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(rgb(ZED_TEXT))
                                    .child("Bank East · Superagent"),
                            )
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(rgb(ZED_TEXT_MUTED))
                                    .child("Surface offers 230V AC · Interior holds 48V cells"),
                            ),
                    )
                    .child(
                        switch_pill(
                            "s5-wall-sw",
                            if opaque { "OPAQUE" } else { "TRANSPARENT" },
                            opaque,
                            if opaque { rgb(ZED_AMBER) } else { rgb(ZED_RED) },
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.bank_east_opaque = !this.world.bank_east_opaque;
                            this.recompute(cx);
                        })),
                    ),
            );

        if opaque && !self.xray_enabled {
            bank_frame = bank_frame.child(
                div()
                    .flex_1()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_CHROME))
                    .border_1()
                    .border_color(rgb(ZED_BORDER))
                    .p_4()
                    .flex()
                    .flex_col()
                    .items_center()
                    .justify_center()
                    .gap_2()
                    .child(tag("can_observe(ui_console, interior) == false", rgb(ZED_AMBER)))
                    .child(
                        div()
                            .text_size(px(12.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .text_center()
                            .child("3 interior 48V cells are sealed behind Bank East's opaque boundary—even this UI cannot observe them."),
                    )
                    .child(
                        ghost_button("s5-xray", "Peek via directory_of X-Ray", false, rgb(ZED_PURPLE))
                            .on_click(cx.listener(|this, _, _, cx| {
                                this.xray_enabled = true;
                                this.recompute(cx);
                            })),
                    ),
            );
        } else {
            bank_frame = bank_frame.child(
                div()
                    .flex_1()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_CHROME))
                    .border_1()
                    .border_color(if opaque {
                        rgb(ZED_PURPLE)
                    } else {
                        rgb(ZED_RED)
                    })
                    .p_3()
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .child(tag(
                                if opaque {
                                    "directory_of X-Ray (UI runtime still blind)"
                                } else {
                                    "Wall open · direct interior visibility"
                                },
                                if opaque {
                                    rgb(ZED_PURPLE)
                                } else {
                                    rgb(ZED_RED)
                                },
                            ))
                            .when(opaque, |el| {
                                el.child(
                                    ghost_button(
                                        "s5-close-xray",
                                        "Hide",
                                        false,
                                        rgb(ZED_TEXT_MUTED),
                                    )
                                    .on_click(cx.listener(
                                        |this, _, _, cx| {
                                            this.xray_enabled = false;
                                            this.recompute(cx);
                                        },
                                    )),
                                )
                            }),
                    )
                    .child(cell_row(
                        "EastCell 1",
                        "48V DC · 800W",
                        !opaque && m.pierce_drawn_watts > 0,
                    ))
                    .child(cell_row("EastCell 2", "48V DC · 800W", false))
                    .child(cell_row("EastCell 3", "48V DC · 800W", false)),
            );
        }

        stage_frame(900.0, 370.0)
            .child(wires_layer(vec![w_surface, w_pierce]))
            .child(wire_label(
                540.0,
                112.0,
                115.0,
                "230V · 1000W",
                rgb(ZED_GREEN),
            ))
            .child(wire_label(
                540.0,
                252.0,
                135.0,
                if opaque {
                    "48V tap BLOCKED"
                } else {
                    "48V BREACH · 500W"
                },
                rgb(ZED_RED),
            ))
            .child(bank_frame)
            .child(
                node_box(
                    "s5-hosp",
                    615.0,
                    108.0,
                    250.0,
                    if opaque {
                        rgb(ZED_BORDER_STRONG)
                    } else {
                        rgb(ZED_RED)
                    },
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::HospitalPierceCell1, false, cx);
                }))
                .child(node_header("Hospital ICU", "External peer", None))
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .child(
                            div()
                                .text_size(px(12.0))
                                .text_color(rgb(ZED_TEXT_MUTED))
                                .child("Surface 230V"),
                        )
                        .child(tag(format!("{}W", m.hospital_drawn_watts), rgb(ZED_GREEN))),
                )
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .child(
                            div()
                                .text_size(px(12.0))
                                .text_color(rgb(ZED_TEXT_MUTED))
                                .child("Direct 48V tap"),
                        )
                        .child(tag(
                            if opaque {
                                String::from("BLOCKED")
                            } else {
                                format!("{}W", m.pierce_drawn_watts)
                            },
                            rgb(ZED_RED),
                        )),
                ),
            )
    }

    // ========================================================================
    // STEP 6 · Target vs Scope & Decoupled UI
    // ========================================================================

    fn stage_6_scope(&self, cx: &mut Context<Self>) -> Div {
        let ui_in_scope = self.world.ui_in_bank_east_scope;
        let m = &self.snapshot.metrics;

        let wires = vec![
            Wire::solid((285.0, 165.0), (555.0, 72.0), rgb(ZED_GREEN)).with_width(2.5),
            Wire::dotted((285.0, 185.0), (555.0, 185.0), rgb(ZED_BLUE)),
            Wire::dashed((555.0, 212.0), (292.0, 212.0), rgb(ZED_RED)).with_blocked_mark(),
            if ui_in_scope {
                Wire::dotted((285.0, 205.0), (555.0, 315.0), rgb(ZED_BLUE))
            } else {
                Wire::dashed((285.0, 205.0), (555.0, 315.0), rgb(ZED_TEXT_SUBTLE))
            },
        ];

        stage_frame(900.0, 395.0)
            .child(wires_layer(wires))
            .child(wire_label(
                420.0,
                96.0,
                130.0,
                "in target · 1000W",
                rgb(ZED_GREEN),
            ))
            .child(wire_label(
                420.0,
                173.0,
                145.0,
                "scope only · witness",
                rgb(ZED_BLUE),
            ))
            .child(wire_label(
                420.0,
                228.0,
                155.0,
                "hijack BLOCKED (0W)",
                rgb(ZED_RED),
            ))
            // Bank East (respecting UiConsole's actual can_observe!)
            .child(
                node_box(
                    "s6-bank",
                    40.0,
                    125.0,
                    245.0,
                    if ui_in_scope {
                        rgb(ZED_BLUE)
                    } else {
                        rgb(ZED_BORDER)
                    },
                    true,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::EastGrantHospital, false, cx);
                }))
                .child(node_header("Bank East", "Power grant promiser", None))
                .child(if self.is_observed(PromiseKey::EastGrantHospital) {
                    tag(
                        format!("Observed: +{}W grant", m.hospital_grant_watts),
                        rgb(ZED_GREEN),
                    )
                } else {
                    tag("OUT OF SCOPE (UI blind)", rgb(ZED_TEXT_MUTED))
                })
                .child(
                    div()
                        .text_size(px(11.0))
                        .text_color(rgb(ZED_TEXT_SUBTLE))
                        .child("target = {Hospital} · scope adds silent listeners"),
                ),
            )
            // Hospital (in target)
            .child(
                node_box("s6-hosp", 555.0, 24.0, 305.0, rgb(ZED_GREEN), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::HospitalDraw, false, cx);
                    }))
                    .child(node_header(
                        "Hospital ICU",
                        "In target — can bind & draw",
                        Some(("1000W", rgb(ZED_GREEN).into())),
                    ))
                    .child(power_bar(
                        m.hospital_drawn_watts,
                        1000,
                        rgb(ZED_GREEN),
                        270.0,
                    )),
            )
            // Site Auditor (in scope \ target)
            .child(
                node_box(
                    "s6-auditor",
                    555.0,
                    142.0,
                    305.0,
                    rgb(ZED_BORDER_STRONG),
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::AuditorHijack, false, cx);
                }))
                .child(node_header(
                    "Site Auditor",
                    "In scope \\ target — passive witness",
                    Some((
                        &format!("{}W hijack", m.hijack_drawn_watts),
                        rgb(ZED_RED).into(),
                    )),
                ))
                .child(
                    div()
                        .text_size(px(12.0))
                        .text_color(rgb(ZED_BLUE))
                        .child(format!(
                            "Passively observes {}W of active grants",
                            m.auditor_witnessed_watts
                        )),
                ),
            )
            // UiConsole (with scope decoupling switch!)
            .child(
                node_box(
                    "s6-ui",
                    555.0,
                    264.0,
                    305.0,
                    if ui_in_scope {
                        rgb(ZED_BLUE)
                    } else {
                        rgb(ZED_BORDER)
                    },
                    false,
                )
                .child(node_header(
                    "UiConsole (This App)",
                    "Also just a peer in scope \\ target",
                    None,
                ))
                .child(
                    switch_pill(
                        "s6-scope-sw",
                        "BankEast includes UiConsole in scope",
                        ui_in_scope,
                        rgb(ZED_BLUE),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.ui_in_bank_east_scope = !this.world.ui_in_bank_east_scope;
                        this.recompute(cx);
                    })),
                ),
            )
    }

    // ========================================================================
    // STEP 7 · Semantic Spacetime γ(3,4) & Causal Light Cones (J⁻ / J⁺)
    // ========================================================================

    fn stage_7_cones(&self, cx: &mut Context<Self>) -> Div {
        let m = &self.snapshot.metrics;
        let wire_color = |src: PromiseKey, dst: PromiseKey| -> (Hsla, f32) {
            let cs = self.cone_of(src);
            let cd = self.cone_of(dst);
            if matches!(
                (cs, cd),
                (
                    ConeRelation::ReverseCause,
                    ConeRelation::ReverseCause | ConeRelation::Selected
                )
            ) {
                (rgb(ZED_AMBER).into(), 2.4)
            } else if matches!(
                (cs, cd),
                (
                    ConeRelation::Selected | ConeRelation::ForwardEffect,
                    ConeRelation::ForwardEffect
                )
            ) {
                (rgb(ZED_PURPLE).into(), 2.4)
            } else {
                (Hsla::from(rgb(ZED_TEXT_SUBTLE)).opacity(0.32), 1.4)
            }
        };

        let edge_pairs = [
            (
                PromiseKey::MainsSupply,
                (185.0, 52.0),
                PromiseKey::EastSenseMains,
                (240.0, 52.0),
            ),
            (
                PromiseKey::EastCell2Power,
                (185.0, 152.0),
                PromiseKey::EastGrantClinic,
                (240.0, 152.0),
            ),
            (
                PromiseKey::EastSenseMains,
                (415.0, 62.0),
                PromiseKey::EastGrantClinic,
                (240.0, 142.0),
            ),
            (
                PromiseKey::EastGrantClinic,
                (415.0, 152.0),
                PromiseKey::ClinicDraw,
                (475.0, 152.0),
            ),
            (
                PromiseKey::AuxSupply,
                (415.0, 252.0),
                PromiseKey::ClinicAux,
                (705.0, 118.0),
            ),
            (
                PromiseKey::ClinicDraw,
                (645.0, 138.0),
                PromiseKey::ClinicAux,
                (705.0, 108.0),
            ),
            (
                PromiseKey::ClinicDraw,
                (645.0, 166.0),
                PromiseKey::ClinicDiesel,
                (705.0, 212.0),
            ),
            (
                PromiseKey::WestCell1Power,
                (185.0, 355.0),
                PromiseKey::WestGrantLab,
                (240.0, 355.0),
            ),
            (
                PromiseKey::WestGrantLab,
                (415.0, 355.0),
                PromiseKey::LabDraw,
                (475.0, 355.0),
            ),
            (
                PromiseKey::MainsSupply,
                (185.0, 66.0),
                PromiseKey::FactoryDraw,
                (475.0, 265.0),
            ),
        ];

        let wires = edge_pairs
            .into_iter()
            .map(|(s, p0, d, p1)| {
                let (col, w) = wire_color(s, d);
                Wire::solid(p0, p1, col).with_width(w)
            })
            .collect();

        stage_frame(900.0, 456.0)
            .child(wires_layer(wires))
            // Col 1
            .child(self.cone_node(
                (20.0, 20.0, 165.0),
                PromiseKey::MainsSupply,
                "Mains",
                "230V · 5000W",
                cx,
            ))
            .child(self.cone_node(
                (20.0, 120.0, 165.0),
                PromiseKey::EastCell2Power,
                "East Cells",
                "48V · 1600W",
                cx,
            ))
            .child(self.cone_node(
                (20.0, 302.0, 165.0),
                PromiseKey::WestCell1Power,
                "WestCell 1",
                if self.world.west_cell1_ok {
                    "600W · OK"
                } else {
                    "FAULT"
                },
                cx,
            ))
            .child(
                div()
                    .absolute()
                    .left(px(20.0))
                    .top(px(368.0))
                    .w(px(165.0))
                    .child(
                        switch_pill(
                            "s7-west-sw",
                            "Perturb W1",
                            self.world.west_cell1_ok,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.west_cell1_ok = !this.world.west_cell1_ok;
                            this.recompute(cx);
                        })),
                    ),
            )
            // Col 2
            .child(self.cone_node(
                (240.0, 20.0, 175.0),
                PromiseKey::EastSenseMains,
                "BankEast −sense",
                "mains out",
                cx,
            ))
            .child(self.cone_node(
                (240.0, 120.0, 175.0),
                PromiseKey::EastGrantClinic,
                "BankEast +grant",
                &format!("Clinic {}W", m.clinic_grant_watts),
                cx,
            ))
            .child(self.cone_node(
                (240.0, 220.0, 175.0),
                PromiseKey::AuxSupply,
                "Aux Bus",
                "500W supply",
                cx,
            ))
            .child(self.cone_node(
                (240.0, 322.0, 175.0),
                PromiseKey::WestGrantLab,
                "BankWest +grant",
                &format!("Lab {}W", m.lab_west_watts),
                cx,
            ))
            // Col 3
            .child(self.cone_node(
                (475.0, 120.0, 170.0),
                PromiseKey::ClinicDraw,
                "Clinic −draw",
                &format!("{}W primary", m.clinic_drawn_watts),
                cx,
            ))
            .child(self.cone_node(
                (475.0, 210.0, 170.0),
                PromiseKey::FactoryDraw,
                "Factory −draw",
                &format!("{}W", m.factory_drawn_watts),
                cx,
            ))
            .child(
                div()
                    .absolute()
                    .left(px(475.0))
                    .top(px(276.0))
                    .w(px(170.0))
                    .child(
                        switch_pill(
                            "s7-fac-sw",
                            "Perturb Factory",
                            self.world.factory_feeder_mains_up,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.factory_feeder_mains_up =
                                !this.world.factory_feeder_mains_up;
                            this.recompute(cx);
                        })),
                    ),
            )
            .child(self.cone_node(
                (475.0, 322.0, 170.0),
                PromiseKey::LabDraw,
                "Lab −draw",
                &format!("{}W", m.lab_drawn_watts),
                cx,
            ))
            // Col 4
            .child(self.cone_node(
                (705.0, 75.0, 175.0),
                PromiseKey::ClinicAux,
                "Clinic −aux",
                &format!("+{}W residual", m.clinic_aux_watts),
                cx,
            ))
            .child(self.cone_node(
                (705.0, 180.0, 175.0),
                PromiseKey::ClinicDiesel,
                "Clinic +diesel",
                if m.clinic_diesel_watts > 0 {
                    "800W ON"
                } else {
                    "standby"
                },
                cx,
            ))
            // Crisp legend bar using styled J− / J+ superscript badges
            .child(
                div()
                    .absolute()
                    .left(px(20.0))
                    .top(px(412.0))
                    .w(px(860.0))
                    .flex()
                    .justify_center()
                    .child(
                        div()
                            .px_3()
                            .py(px(5.0))
                            .rounded(px(6.0))
                            .bg(rgb(ZED_CHROME))
                            .border_1()
                            .border_color(rgb(ZED_BORDER))
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap_3()
                            .child(tag("SEL", rgb(ZED_BLUE)))
                            .child(cone_tag("−", "reverse causes", rgb(ZED_AMBER)))
                            .child(cone_tag("+", "forward effects", rgb(ZED_PURPLE)))
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(rgb(ZED_TEXT_MUTED))
                                    .child("Dimmed = outside cone (Law III invariant)"),
                            ),
                    ),
            )
    }

    fn cone_node(
        &self,
        rect: (f32, f32, f32),
        key: PromiseKey,
        title: &'static str,
        subtitle: &str,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let (x, y, w) = rect;
        let cone = self.cone_of(key);
        let (border, pill): (Hsla, Option<Div>) = match cone {
            ConeRelation::Selected => (rgb(ZED_BLUE).into(), Some(tag("SEL", rgb(ZED_BLUE)))),
            ConeRelation::ReverseCause => (
                rgb(ZED_AMBER).into(),
                Some(
                    div()
                        .px(px(6.0))
                        .py(px(1.0))
                        .rounded(px(4.0))
                        .bg(Hsla::from(rgb(ZED_AMBER)).opacity(0.14))
                        .child(sup_symbol("J", "−", 11.0, rgb(ZED_AMBER))),
                ),
            ),
            ConeRelation::ForwardEffect => (
                rgb(ZED_PURPLE).into(),
                Some(
                    div()
                        .px(px(6.0))
                        .py(px(1.0))
                        .rounded(px(4.0))
                        .bg(Hsla::from(rgb(ZED_PURPLE)).opacity(0.14))
                        .child(sup_symbol("J", "+", 11.0, rgb(ZED_PURPLE))),
                ),
            ),
            ConeRelation::Outside | ConeRelation::NoneSelected => (rgb(ZED_BORDER).into(), None),
        };
        let dimmed = cone == ConeRelation::Outside;

        div()
            .id(("cone-node", key.index()))
            .absolute()
            .left(px(x))
            .top(px(y))
            .w(px(w))
            .p(px(10.0))
            .rounded(px(8.0))
            .cursor_pointer()
            .bg(rgb(ZED_SURFACE))
            .border_1()
            .when(cone == ConeRelation::Selected, gpui::Styled::border_2)
            .border_color(border)
            .hover(|s| s.bg(rgb(ZED_SURFACE_HOVER)))
            .when(dimmed, |el| el.opacity(0.35))
            .flex()
            .flex_col()
            .gap(px(4.0))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .gap_1()
                    .child(
                        div()
                            .text_size(px(12.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(rgb(ZED_TEXT))
                            .child(title),
                    )
                    .when_some(pill, gpui::ParentElement::child),
            )
            .child(
                div()
                    .text_size(px(11.0))
                    .text_color(rgb(ZED_TEXT_MUTED))
                    .child(subtitle.to_owned()),
            )
            .on_click(cx.listener(move |this, _, _, cx| {
                this.select_and_inspect(key, false, cx);
            }))
    }

    // ========================================================================
    // STEP 8 · Full Interactive Microgrid Sandbox
    // ========================================================================

    fn stage_8_sandbox(&self, cx: &mut Context<Self>) -> Div {
        let m = &self.snapshot.metrics;
        let wires = vec![
            if self.world.hospital_feeder_mains_up {
                Wire::solid((215.0, 70.0), (305.0, 120.0), rgb(ZED_GREEN))
            } else {
                Wire::dashed((215.0, 70.0), (305.0, 120.0), rgb(ZED_RED))
            },
            if self.world.factory_feeder_mains_up {
                Wire::solid((215.0, 82.0), (635.0, 390.0), rgb(ZED_GREEN))
            } else {
                Wire::dotted((215.0, 82.0), (635.0, 390.0), rgb(ZED_TEXT_SUBTLE))
            },
            if self.snapshot.shed_status == ProposalStatus::BilaterallyBound {
                Wire::solid((215.0, 215.0), (635.0, 58.0), rgb(ZED_BLUE))
            } else if self.proposals.shed_hospital_600w {
                Wire::dashed((215.0, 215.0), (635.0, 58.0), rgb(ZED_AMBER))
            } else {
                Wire::dotted((215.0, 215.0), (635.0, 58.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.hospital_grant_watts > 0 {
                Wire::solid((555.0, 95.0), (635.0, 72.0), rgb(ZED_GREEN))
            } else {
                Wire::dotted((555.0, 95.0), (635.0, 72.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.clinic_grant_watts > 0 {
                Wire::solid((555.0, 155.0), (635.0, 180.0), rgb(ZED_GREEN))
            } else {
                Wire::dotted((555.0, 155.0), (635.0, 180.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.clinic_aux_watts > 0 {
                Wire::solid((215.0, 375.0), (635.0, 200.0), rgb(ZED_BLUE))
            } else {
                Wire::dotted((215.0, 375.0), (635.0, 200.0), rgb(ZED_TEXT_SUBTLE))
            },
            if m.lab_west_watts > 0 {
                Wire::solid((555.0, 365.0), (635.0, 295.0), rgb(ZED_BLUE))
            } else {
                Wire::dotted((555.0, 365.0), (635.0, 295.0), rgb(ZED_TEXT_SUBTLE))
            },
        ];

        stage_frame(900.0, 455.0)
            .child(wires_layer(wires))
            // Col 1: Mains, UiConsole, Aux
            .child(
                node_box("s8-mains", 15.0, 20.0, 200.0, rgb(ZED_BORDER_STRONG), false)
                    .child(node_header("Mains (5000W)", "Split feeders", None))
                    .child(
                        switch_pill(
                            "s8-mh",
                            "Hospital feeder",
                            self.world.hospital_feeder_mains_up,
                            rgb(ZED_GREEN),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.hospital_feeder_mains_up =
                                !this.world.hospital_feeder_mains_up;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        switch_pill(
                            "s8-mf",
                            "Factory feeder",
                            self.world.factory_feeder_mains_up,
                            rgb(ZED_GREEN),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.factory_feeder_mains_up =
                                !this.world.factory_feeder_mains_up;
                            this.recompute(cx);
                        })),
                    ),
            )
            .child(
                node_box("s8-ui", 15.0, 165.0, 200.0, rgb(ZED_BLUE), false)
                    .child(node_header("UiConsole", "This app (agent)", None))
                    .child(
                        switch_pill(
                            "s8-sh",
                            "+Shed Hospital",
                            self.proposals.shed_hospital_600w,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.proposals.shed_hospital_600w = !this.proposals.shed_hospital_600w;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        switch_pill(
                            "s8-sc",
                            "+Strict Clinic",
                            self.proposals.clinic_strict_800w,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.proposals.clinic_strict_800w = !this.proposals.clinic_strict_800w;
                            this.recompute(cx);
                        })),
                    ),
            )
            .child(
                node_box("s8-aux", 15.0, 330.0, 200.0, rgb(ZED_BORDER_STRONG), false).child(
                    node_header(
                        "Aux Bus",
                        "500W → Clinic",
                        Some((
                            if m.clinic_aux_watts > 0 {
                                "ACTIVE"
                            } else {
                                "IDLE"
                            },
                            rgb(ZED_BLUE).into(),
                        )),
                    ),
                ),
            )
            // Col 2: Bank East + Bank West
            .child(
                node_box(
                    "s8-east",
                    305.0,
                    20.0,
                    250.0,
                    if self.world.bank_east_opaque {
                        rgb(ZED_AMBER)
                    } else {
                        rgb(ZED_RED)
                    },
                    true,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::EastGrantHospital, false, cx);
                }))
                .child(node_header(
                    "Bank East",
                    if self.is_observed(PromiseKey::EastGrantHospital) {
                        "230V inverter · 48V cells"
                    } else {
                        "OUT OF SCOPE (UI blind)"
                    },
                    None,
                ))
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .gap(px(5.0))
                        .child(
                            switch_pill("s8-e1", "E1", self.world.east_cell1_ok, rgb(ZED_GREEN))
                                .flex_1()
                                .on_click(cx.listener(|this, _, _, cx| {
                                    this.world.east_cell1_ok = !this.world.east_cell1_ok;
                                    this.recompute(cx);
                                })),
                        )
                        .child(
                            switch_pill("s8-e2", "E2", self.world.east_cell2_ok, rgb(ZED_GREEN))
                                .flex_1()
                                .on_click(cx.listener(|this, _, _, cx| {
                                    this.world.east_cell2_ok = !this.world.east_cell2_ok;
                                    this.recompute(cx);
                                })),
                        )
                        .child(
                            switch_pill("s8-e3", "E3", self.world.east_cell3_ok, rgb(ZED_GREEN))
                                .flex_1()
                                .on_click(cx.listener(|this, _, _, cx| {
                                    this.world.east_cell3_ok = !this.world.east_cell3_ok;
                                    this.recompute(cx);
                                })),
                        ),
                )
                .child(
                    switch_pill(
                        "s8-op",
                        if self.world.bank_east_opaque {
                            "Wall: OPAQUE"
                        } else {
                            "Wall: OPEN"
                        },
                        self.world.bank_east_opaque,
                        rgb(ZED_AMBER),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.bank_east_opaque = !this.world.bank_east_opaque;
                        this.recompute(cx);
                    })),
                )
                .child(
                    switch_pill(
                        "s8-ui-sc",
                        "UI in scope",
                        self.world.ui_in_bank_east_scope,
                        rgb(ZED_BLUE),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.ui_in_bank_east_scope = !this.world.ui_in_bank_east_scope;
                        this.recompute(cx);
                    })),
                )
                .child(
                    switch_pill(
                        "s8-deg",
                        if self.world.east_cell_watts == 800 {
                            "Cells: 800W"
                        } else {
                            "Cells: 400W"
                        },
                        self.world.east_cell_watts == 800,
                        rgb(ZED_AMBER),
                    )
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.world.east_cell_watts = if this.world.east_cell_watts == 800 {
                            400
                        } else {
                            800
                        };
                        this.recompute(cx);
                    })),
                ),
            )
            .child(
                node_box("s8-west", 305.0, 320.0, 250.0, rgb(ZED_BORDER_STRONG), true)
                    .child(node_header("Bank West", "Opaque fallback → Lab", None))
                    .child(
                        switch_pill(
                            "s8-w1",
                            "WestCell 1 (600W)",
                            self.world.west_cell1_ok,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.west_cell1_ok = !this.world.west_cell1_ok;
                            this.recompute(cx);
                        })),
                    ),
            )
            // Col 3: Loads
            .child(
                node_box("s8-hosp", 635.0, 20.0, 250.0, rgb(ZED_BORDER_STRONG), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::HospitalDraw, false, cx);
                    }))
                    .child(node_header(
                        "Hospital ICU (P1)",
                        &format!("{}/{}W", m.hospital_drawn_watts, m.hospital_req_watts),
                        None,
                    ))
                    .child(power_bar(
                        m.hospital_drawn_watts,
                        1000,
                        rgb(ZED_GREEN),
                        216.0,
                    ))
                    .child(
                        switch_pill(
                            "s8-ha",
                            "Accept UI (−)",
                            self.world.hospital_accepts_ui,
                            rgb(ZED_GREEN),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.hospital_accepts_ui = !this.world.hospital_accepts_ui;
                            this.recompute(cx);
                        })),
                    ),
            )
            .child(
                node_box(
                    "s8-clinic",
                    635.0,
                    145.0,
                    250.0,
                    rgb(ZED_BORDER_STRONG),
                    false,
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.select_and_inspect(PromiseKey::ClinicDraw, false, cx);
                }))
                .child(node_header(
                    "Clinic (P2)",
                    &if m.clinic_diesel_watts > 0 {
                        format!("DIESEL {}W", m.clinic_diesel_watts)
                    } else if m.clinic_aux_watts > 0 {
                        format!("{}W + {}W Aux", m.clinic_drawn_watts, m.clinic_aux_watts)
                    } else {
                        format!("{}W", m.clinic_drawn_watts)
                    },
                    None,
                ))
                .child(power_bar(
                    m.clinic_drawn_watts
                        .saturating_add(m.clinic_aux_watts)
                        .saturating_add(m.clinic_diesel_watts),
                    800,
                    if m.clinic_diesel_watts > 0 {
                        rgb(ZED_AMBER)
                    } else {
                        rgb(ZED_GREEN)
                    },
                    216.0,
                )),
            )
            .child(
                node_box("s8-lab", 635.0, 252.0, 250.0, rgb(ZED_BORDER_STRONG), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::LabDraw, false, cx);
                    }))
                    .child(node_header(
                        "Research Lab (P3)",
                        &format!("{}W drawn", m.lab_drawn_watts),
                        None,
                    ))
                    .child(power_bar(m.lab_drawn_watts, 500, rgb(ZED_BLUE), 216.0)),
            )
            .child(
                node_box("s8-fac", 635.0, 355.0, 250.0, rgb(ZED_BORDER_STRONG), false)
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.select_and_inspect(PromiseKey::FactoryDraw, false, cx);
                    }))
                    .child(node_header(
                        "Factory + Auditor",
                        &format!(
                            "Factory {}W · Witnessed {}W",
                            m.factory_drawn_watts, m.auditor_witnessed_watts
                        ),
                        None,
                    )),
            )
    }

    fn east_available_watts(&self) -> u32 {
        let count = usize::from(self.world.east_cell1_ok)
            .saturating_add(usize::from(self.world.east_cell2_ok))
            .saturating_add(usize::from(self.world.east_cell3_ok));
        if count < 2 {
            0
        } else {
            let c_u32 = u32::try_from(count).unwrap_or(0);
            c_u32.saturating_mul(self.world.east_cell_watts)
        }
    }

    // ========================================================================
    // Optional Collapsible Right Inspector Drawer (CLOSED by default!)
    // ========================================================================

    fn render_inspector_drawer(&self, cx: &mut Context<Self>) -> Div {
        div()
            .w(px(360.0))
            .h_full()
            .bg(rgb(ZED_PANEL))
            .border_l_1()
            .border_color(rgb(ZED_BORDER))
            .flex()
            .flex_col()
            // Drawer tab strip
            .child(
                div()
                    .px_3()
                    .py_2()
                    .bg(rgb(ZED_CHROME))
                    .border_b_1()
                    .border_color(rgb(ZED_BORDER))
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .gap_1()
                            .child(
                                ghost_button(
                                    "tab-promise",
                                    "Promise",
                                    self.inspector_tab == InspectorTab::Promise,
                                    rgb(ZED_BLUE),
                                )
                                .on_click(cx.listener(
                                    |this, _, _, cx| {
                                        this.inspector_tab = InspectorTab::Promise;
                                        cx.notify();
                                    },
                                )),
                            )
                            .child(
                                ghost_button(
                                    "tab-lint",
                                    if self.snapshot.lint_entries.is_empty() {
                                        "Lint & SST"
                                    } else {
                                        "Lint (!)"
                                    },
                                    self.inspector_tab == InspectorTab::LintAndSst,
                                    if self.snapshot.lint_entries.is_empty() {
                                        rgb(ZED_PURPLE)
                                    } else {
                                        rgb(ZED_RED)
                                    },
                                )
                                .on_click(cx.listener(
                                    |this, _, _, cx| {
                                        this.inspector_tab = InspectorTab::LintAndSst;
                                        cx.notify();
                                    },
                                )),
                            )
                            .child(
                                ghost_button(
                                    "tab-ui",
                                    "UI Agent",
                                    self.inspector_tab == InspectorTab::UiAgent,
                                    rgb(ZED_GREEN),
                                )
                                .on_click(cx.listener(
                                    |this, _, _, cx| {
                                        this.inspector_tab = InspectorTab::UiAgent;
                                        cx.notify();
                                    },
                                )),
                            ),
                    )
                    .child(
                        ghost_button("close-insp", "✕", false, rgb(ZED_TEXT_MUTED)).on_click(
                            cx.listener(|this, _, _, cx| {
                                this.inspector_open = false;
                                cx.notify();
                            }),
                        ),
                    ),
            )
            // Scrollable drawer body
            .child(
                div()
                    .id("inspector-body")
                    .flex_1()
                    .overflow_y_scroll()
                    .p_3()
                    .flex()
                    .flex_col()
                    .gap_3()
                    .child(match self.inspector_tab {
                        InspectorTab::Promise => self.render_promise_tab(cx),
                        InspectorTab::LintAndSst => self.render_lint_tab(cx),
                        InspectorTab::UiAgent => self.render_ui_agent_tab(cx),
                    }),
            )
    }

    fn render_promise_tab(&self, cx: &mut Context<Self>) -> Div {
        let mut root = div().flex().flex_col().gap_3();

        if let Some(sel_key) = self.snapshot.selected
            && let Some(card) = self.snapshot.cards.get(&sel_key)
        {
            let vis_text = match &card.visibility {
                EpistemicView::Observed { value_badge, .. } => {
                    format!("can_observe = true · {value_badge}")
                }
                EpistemicView::BehindOpaqueWall { wall, .. } => {
                    format!("can_observe = false (behind {})", wall.label())
                }
                EpistemicView::OutOfScope => String::from("can_observe = false (out of scope)"),
            };

            root = root.child(
                div()
                    .p_3()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_SURFACE))
                    .border_1()
                    .border_color(rgb(ZED_BORDER_STRONG))
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .child(
                                div()
                                    .text_size(px(13.0))
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(rgb(ZED_TEXT))
                                    .child(format!("{} {}", card.polarity, sel_key.short_name())),
                            )
                            .child(tag(sel_key.payload_type(), rgb(ZED_BLUE))),
                    )
                    .child(
                        div()
                            .text_size(px(12.0))
                            .text_color(rgb(ZED_TEXT_MUTED))
                            .child(sel_key.description()),
                    )
                    .child(kv_row("Promiser", card.promiser.label()))
                    .child(kv_row("Target", &join_agents(&card.target)))
                    .child(kv_row("Scope", &join_agents(&card.scope)))
                    .child(kv_row(
                        "Stratum",
                        &if card.stratum == 0 {
                            String::from("rank 0 (root)")
                        } else {
                            format!("rank {} (Law IV)", card.stratum)
                        },
                    ))
                    .child(kv_row("Visibility", &vis_text))
                    .child(kv_row("Deps", &join_keys(&card.direct_deps)))
                    .child(kv_row("Dependents", &join_keys(&card.direct_dependents)))
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .gap_2()
                            .pt_1()
                            .child(cone_tag(
                                "−",
                                format!("causes: {}", self.snapshot.selected_j_minus_count),
                                rgb(ZED_AMBER),
                            ))
                            .child(cone_tag(
                                "+",
                                format!("effects: {}", self.snapshot.selected_j_plus_count),
                                rgb(ZED_PURPLE),
                            )),
                    ),
            );
        } else {
            root = root.child(
                div()
                    .text_size(px(12.0))
                    .text_color(rgb(ZED_TEXT_MUTED))
                    .child("Click any node on the canvas or a promise below to inspect its formal structure."),
            );
        }

        // Compact clickable list of all promises in the snapshot
        root.child(
            div()
                .flex()
                .flex_col()
                .gap(px(3.0))
                .child(
                    div()
                        .text_size(px(11.0))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(rgb(ZED_TEXT_SUBTLE))
                        .child(format!("ALL PROMISES ({})", self.snapshot.total_promises)),
                )
                .children(self.snapshot.cards.values().map(|card| {
                    let key = card.key;
                    let is_sel = self.snapshot.selected == Some(key);
                    let badge_txt = match &card.visibility {
                        EpistemicView::Observed { value_badge, .. } => value_badge.clone(),
                        EpistemicView::BehindOpaqueWall { xray_badge, .. } => {
                            xray_badge.clone().unwrap_or_else(|| String::from("sealed"))
                        }
                        EpistemicView::OutOfScope => String::from("out of scope"),
                    };
                    div()
                        .id(("insp-row", key.index()))
                        .px_2()
                        .py(px(5.0))
                        .rounded(px(5.0))
                        .cursor_pointer()
                        .bg(if is_sel {
                            rgb(ZED_SURFACE_HOVER)
                        } else {
                            rgb(ZED_CHROME)
                        })
                        .hover(|s| s.bg(rgb(ZED_SURFACE)))
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .gap_2()
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .gap(px(6.0))
                                .child(
                                    div()
                                        .text_size(px(11.0))
                                        .font_weight(FontWeight::BOLD)
                                        .text_color(match card.polarity {
                                            Polarity::Plus => rgb(ZED_GREEN),
                                            Polarity::Minus => rgb(ZED_BLUE),
                                        })
                                        .child(match card.polarity {
                                            Polarity::Plus => "+",
                                            Polarity::Minus => "−",
                                        }),
                                )
                                .child(div().text_size(px(11.0)).text_color(rgb(ZED_TEXT)).child(
                                    format!("{}.{}", card.promiser.label(), key.short_name()),
                                )),
                        )
                        .child(
                            div()
                                .text_size(px(10.0))
                                .text_color(rgb(ZED_TEXT_SUBTLE))
                                .child(badge_txt),
                        )
                        .on_click(cx.listener(move |this, _, _, cx| {
                            this.select_and_inspect(key, true, cx);
                        }))
                })),
        )
    }

    fn render_lint_tab(&self, cx: &mut Context<Self>) -> Div {
        let lint = &self.snapshot.lint_entries;
        let sst = &self.snapshot.sst;

        div()
            .flex()
            .flex_col()
            .gap_3()
            .child(
                div()
                    .p_3()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_SURFACE))
                    .border_1()
                    .border_color(if lint.is_empty() {
                        rgb(ZED_BORDER)
                    } else {
                        rgb(ZED_RED)
                    })
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .text_size(px(12.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(if lint.is_empty() {
                                rgb(ZED_GREEN)
                            } else {
                                rgb(ZED_RED)
                            })
                            .child(if lint.is_empty() {
                                "graph.lint() · 0 issues"
                            } else {
                                "graph.lint() · Diagnostics"
                            }),
                    )
                    .when(lint.is_empty(), |el| {
                        el.child(
                            div()
                                .text_size(px(12.0))
                                .text_color(rgb(ZED_TEXT_MUTED))
                                .child("All targets, scopes, opaque walls, and Burgess Complete Information checks pass."),
                        )
                    })
                    .children(lint.iter().enumerate().map(|(i, entry)| {
                        let rel = entry.related_key;
                        div()
                            .id(("lint-item", i))
                            .p_2()
                            .rounded(px(6.0))
                            .cursor_pointer()
                            .bg(Hsla::from(rgb(ZED_RED)).opacity(0.10))
                            .border_1()
                            .border_color(Hsla::from(rgb(ZED_RED)).opacity(0.35))
                            .flex()
                            .flex_col()
                            .gap(px(2.0))
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .font_weight(FontWeight::BOLD)
                                    .text_color(rgb(ZED_RED))
                                    .child(entry.kind),
                            )
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(rgb(ZED_TEXT))
                                    .child(entry.message.clone()),
                            )
                            .on_click(cx.listener(move |this, _, _, cx| {
                                if let Some(k) = rel {
                                    this.select_and_inspect(k, true, cx);
                                }
                            }))
                    })),
            )
            .child(
                div()
                    .p_3()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_SURFACE))
                    .border_1()
                    .border_color(rgb(ZED_BORDER))
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .text_size(px(12.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(rgb(ZED_PURPLE))
                            .child("Semantic Spacetime γ(3,4)"),
                    )
                    .child(kv_row(
                        "Nodes",
                        &format!("{} Thing · {} Event · {} Concept", sst.things, sst.events, sst.concepts),
                    ))
                    .child(kv_row(
                        "Edges",
                        &format!("{} +L · {} +C · {} +E", sst.leads_to_edges, sst.contains_edges, sst.expresses_edges),
                    ))
                    .child(kv_row(
                        "Causal",
                        &format!("{} sources · {} sinks · {} hubs", sst.causal_sources, sst.causal_sinks, sst.causal_hubs),
                    ))
                    .child(kv_row(
                        "BankEast dir",
                        &format!(
                            "{} agents · {} interior / {} surface",
                            self.snapshot.east_dir.interior_agents,
                            self.snapshot.east_dir.interior_promises,
                            self.snapshot.east_dir.surface_promises
                        ),
                    ))
                    .child(kv_row(
                        "BankWest dir",
                        &format!(
                            "{} agent · {} interior / {} surface",
                            self.snapshot.west_dir.interior_agents,
                            self.snapshot.west_dir.interior_promises,
                            self.snapshot.west_dir.surface_promises
                        ),
                    ))
                    .child(
                        switch_pill(
                            "insp-xray",
                            "Meta-directory X-Ray (directory_of)",
                            self.xray_enabled,
                            rgb(ZED_PURPLE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.xray_enabled = !this.xray_enabled;
                            this.recompute(cx);
                        })),
                    ),
            )
    }

    fn render_ui_agent_tab(&self, cx: &mut Context<Self>) -> Div {
        div()
            .flex()
            .flex_col()
            .gap_3()
            .child(
                div()
                    .p_3()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_SURFACE))
                    .border_1()
                    .border_color(rgb(ZED_BORDER))
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .text_size(px(12.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(rgb(ZED_BLUE))
                            .child("Agent::UiConsole (Merged Subgraph)"),
                    )
                    .child(kv_row(
                        "Observed",
                        &format!(
                            "{}/{} promises via can_observe",
                            self.snapshot.observed_by_ui, self.snapshot.total_promises
                        ),
                    ))
                    .child(kv_row(
                        "Hidden",
                        &format!(
                            "{} behind opaque walls · {} out of scope",
                            self.snapshot.hidden_by_wall, self.snapshot.hidden_by_scope
                        ),
                    ))
                    .child(kv_row(
                        "Bindings",
                        &format!(
                            "{}/3 bilateral UI contracts active",
                            self.snapshot.active_ui_bindings
                        ),
                    ))
                    .child(kv_row("Hospital", status_label(self.snapshot.shed_status)))
                    .child(kv_row("Clinic", status_label(self.snapshot.strict_status)))
                    .child(kv_row(
                        "BankEast",
                        status_label(self.snapshot.reserve_status),
                    )),
            )
            .child(
                div()
                    .p_3()
                    .rounded(px(8.0))
                    .bg(rgb(ZED_SURFACE))
                    .border_1()
                    .border_color(rgb(ZED_BORDER))
                    .flex()
                    .flex_col()
                    .gap_2()
                    .child(
                        div()
                            .text_size(px(11.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(rgb(ZED_TEXT_SUBTLE))
                            .child("QUICK LAB CONTROLS"),
                    )
                    .child(
                        switch_pill(
                            "lab-res",
                            "UI `+`: BankEast min 3 cells",
                            self.proposals.bank_east_reserve_3,
                            rgb(ZED_BLUE),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.proposals.bank_east_reserve_3 =
                                !this.proposals.bank_east_reserve_3;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        switch_pill(
                            "lab-res-acc",
                            "BankEast `−`: Accept UI reserve",
                            self.world.bank_east_accepts_ui,
                            rgb(ZED_GREEN),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.bank_east_accepts_ui = !this.world.bank_east_accepts_ui;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        switch_pill(
                            "lab-pierce",
                            "Probe: Hospital 48V pierce_cell1",
                            self.world.enable_pierce_cell1,
                            rgb(ZED_RED),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.enable_pierce_cell1 = !this.world.enable_pierce_cell1;
                            this.recompute(cx);
                        })),
                    )
                    .child(
                        switch_pill(
                            "lab-hijack",
                            "Probe: SiteAuditor 230V hijack",
                            self.world.enable_auditor_hijack,
                            rgb(ZED_RED),
                        )
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.world.enable_auditor_hijack = !this.world.enable_auditor_hijack;
                            this.recompute(cx);
                        })),
                    ),
            )
    }

    // ========================================================================
    // Minimalist Zed Bottom Status & Stepper Bar (44px)
    // ========================================================================

    fn render_bottom_bar(&self, cx: &mut Context<Self>) -> Div {
        let is_first = self.chapter == ChapterId::OnePromise;
        let is_last = self.chapter == ChapterId::FreeSandbox;

        div()
            .w_full()
            .h(px(46.0))
            .px_4()
            .bg(rgb(ZED_CHROME))
            .border_t_1()
            .border_color(rgb(ZED_BORDER))
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .child(
                ghost_button("nav-prev", "← Previous", false, rgb(ZED_TEXT_MUTED))
                    .when(is_first, |el| el.opacity(0.35))
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.step_chapter(false, cx);
                    })),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap_3()
                    .child(
                        ghost_button("nav-reset", "Reset step", false, rgb(ZED_TEXT_MUTED))
                            .on_click(cx.listener(|this, _, _, cx| {
                                let ch = this.chapter;
                                this.load_chapter(ch, cx);
                            })),
                    )
                    .child(
                        div()
                            .text_size(px(11.0))
                            .text_color(rgb(ZED_TEXT_SUBTLE))
                            .child(if self.embedded {
                                "[ / ] step  ·  i inspect  ·  r reset"
                            } else {
                                "[ / ] step  ·  i inspect  ·  x x-ray  ·  r reset"
                            }),
                    ),
            )
            .child(
                primary_button(
                    "nav-next",
                    if is_last {
                        "Restart Tutorial ↺"
                    } else {
                        "Next Step →"
                    },
                )
                .on_click(cx.listener(|this, _, _, cx| {
                    this.step_chapter(true, cx);
                })),
            )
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
            .on_action(cx.listener(|this, _: &ToggleInspector, _, cx| {
                this.inspector_open = !this.inspector_open;
                cx.notify();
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
            .font(gpui::Font {
                family: "IBM Plex Sans".into(),
                fallbacks: Some(gpui::FontFallbacks::from_fonts(vec![String::from(
                    "DejaVu Sans",
                )])),
                ..gpui::Font::default()
            })
            .bg(rgb(ZED_BG))
            .text_color(rgb(ZED_TEXT))
            .flex()
            .flex_col()
            .child(self.render_top_bar(cx))
            .child(
                div()
                    .flex_1()
                    .min_h(px(0.0))
                    .w_full()
                    .flex()
                    .flex_row()
                    .child(self.render_stage_area(cx))
                    .when(self.inspector_open, |el| {
                        el.child(self.render_inspector_drawer(cx))
                    }),
            )
            .child(self.render_bottom_bar(cx))
    }
}

// ============================================================================
// Clean Local Layout Helpers
// ============================================================================

fn stage_frame(w: f32, h: f32) -> Div {
    div()
        .relative()
        .w(px(w))
        .h(px(h))
        .flex_shrink_0()
        .rounded(px(10.0))
        .bg(rgb(ZED_PANEL))
        .border_1()
        .border_color(rgb(ZED_BORDER))
}

fn node_box(
    id: &'static str,
    x: f32,
    y: f32,
    w: f32,
    border_color: impl Into<Hsla>,
    dashed: bool,
) -> Stateful<Div> {
    let mut el = div()
        .id(id)
        .absolute()
        .left(px(x))
        .top(px(y))
        .w(px(w))
        .p(px(14.0))
        .rounded(px(8.0))
        .cursor_pointer()
        .bg(rgb(ZED_SURFACE))
        .border_1()
        .border_color(border_color.into())
        .hover(|s| s.bg(rgb(ZED_SURFACE_HOVER)))
        .flex()
        .flex_col()
        .gap(px(9.0));
    if dashed {
        el = el.border_dashed();
    }
    el
}

fn node_header(title: &'static str, subtitle: &str, right_pill: Option<(&str, Hsla)>) -> Div {
    div()
        .flex()
        .flex_row()
        .items_start()
        .justify_between()
        .gap_2()
        .child(
            div()
                .flex()
                .flex_col()
                .gap(px(2.0))
                .child(
                    div()
                        .text_size(px(13.0))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(rgb(ZED_TEXT))
                        .child(title),
                )
                .child(
                    div()
                        .text_size(px(11.0))
                        .text_color(rgb(ZED_TEXT_MUTED))
                        .child(subtitle.to_owned()),
                ),
        )
        .when_some(right_pill, |el, (txt, col)| {
            el.child(tag(txt.to_owned(), col))
        })
}

fn cell_row(name: &'static str, spec: &'static str, pierced: bool) -> Div {
    div()
        .px_2()
        .py(px(6.0))
        .rounded(px(5.0))
        .bg(rgb(ZED_SURFACE))
        .border_1()
        .border_color(if pierced {
            rgb(ZED_RED)
        } else {
            rgb(ZED_BORDER)
        })
        .flex()
        .flex_row()
        .items_center()
        .justify_between()
        .child(
            div()
                .text_size(px(12.0))
                .font_weight(FontWeight::MEDIUM)
                .text_color(rgb(ZED_TEXT))
                .child(name),
        )
        .child(
            div()
                .text_size(px(11.0))
                .text_color(if pierced {
                    rgb(ZED_RED)
                } else {
                    rgb(ZED_TEXT_MUTED)
                })
                .child(if pierced { "PIERCED (500W)" } else { spec }),
        )
}

fn kv_row(key: &'static str, value: &str) -> Div {
    div()
        .flex()
        .flex_row()
        .items_start()
        .gap_2()
        .child(
            div()
                .w(px(86.0))
                .flex_shrink_0()
                .text_size(px(11.0))
                .text_color(rgb(ZED_TEXT_SUBTLE))
                .child(key),
        )
        .child(
            div()
                .flex_1()
                .min_w(px(0.0))
                .text_size(px(11.0))
                .text_color(rgb(ZED_TEXT))
                .child(value.to_owned()),
        )
}

fn status_label(s: ProposalStatus) -> &'static str {
    match s {
        ProposalStatus::NotProposed => "idle (not proposed)",
        ProposalStatus::UnacceptedOffer => "unaccepted offer (Law I-c)",
        ProposalStatus::BilaterallyBound => "bilaterally bound (+ / −)",
    }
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
