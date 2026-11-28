//! Zed One Dark palette & GPU-accelerated vector diagram primitives (`canvas` + `PathBuilder`).

use gpui::{
    Div, ElementId, FontWeight, Hsla, PathBuilder, Pixels, Point, SharedString, Stateful, canvas,
    div, point, prelude::*, px, rgb,
};

// ============================================================================
// Zed One Dark Theme Tokens
// ============================================================================

pub const ZED_BG: u32 = 0x0028_2c33;
pub const ZED_CHROME: u32 = 0x0021_252b;
pub const ZED_PANEL: u32 = 0x0025_2931;
pub const ZED_SURFACE: u32 = 0x002e_333c;
pub const ZED_SURFACE_HOVER: u32 = 0x0036_3c46;
pub const ZED_BORDER: u32 = 0x003a_404b;
pub const ZED_BORDER_STRONG: u32 = 0x004c_5464;

pub const ZED_TEXT: u32 = 0x00dc_e0e5;
pub const ZED_TEXT_MUTED: u32 = 0x0092_99a7;
pub const ZED_TEXT_SUBTLE: u32 = 0x0065_6d7c;

pub const ZED_BLUE: u32 = 0x0074_ade8;
pub const ZED_GREEN: u32 = 0x00a1_c181;
pub const ZED_AMBER: u32 = 0x00de_c184;
pub const ZED_RED: u32 = 0x00d0_7277;
pub const ZED_PURPLE: u32 = 0x00b4_8ead;

// ============================================================================
// Vector Promise Wires (drawn cleanly via GPUI canvas + PathBuilder)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireStyle {
    Solid,
    Dashed,
    Dotted,
}

#[derive(Clone, Debug)]
pub struct Wire {
    pub from: (f32, f32),
    pub to: (f32, f32),
    pub color: Hsla,
    pub style: WireStyle,
    pub width: f32,
    pub arrow: bool,
    pub blocked_mark: bool,
}

impl Wire {
    #[must_use]
    pub fn solid(from: (f32, f32), to: (f32, f32), color: impl Into<Hsla>) -> Self {
        Self {
            from,
            to,
            color: color.into(),
            style: WireStyle::Solid,
            width: 2.2,
            arrow: true,
            blocked_mark: false,
        }
    }

    #[must_use]
    pub fn dashed(from: (f32, f32), to: (f32, f32), color: impl Into<Hsla>) -> Self {
        Self {
            from,
            to,
            color: color.into(),
            style: WireStyle::Dashed,
            width: 1.8,
            arrow: true,
            blocked_mark: false,
        }
    }

    #[must_use]
    pub fn dotted(from: (f32, f32), to: (f32, f32), color: impl Into<Hsla>) -> Self {
        Self {
            from,
            to,
            color: color.into(),
            style: WireStyle::Dotted,
            width: 1.8,
            arrow: true,
            blocked_mark: false,
        }
    }

    #[must_use]
    pub const fn with_blocked_mark(mut self) -> Self {
        self.blocked_mark = true;
        self.arrow = false;
        self
    }

    #[must_use]
    pub const fn with_width(mut self, width: f32) -> Self {
        self.width = width;
        self
    }
}

/// Paints all smooth cubic-Bézier promise wires, arrowheads, and blocked-wall `×` markers
/// relative to the parent stage's top-left origin.
#[must_use]
pub fn wires_layer(wires: Vec<Wire>) -> Div {
    div().absolute().inset_0().size_full().child(
        canvas(
            move |_, _, _| {},
            move |bounds, (), window, _| {
                let ox = f32::from(bounds.origin.x);
                let oy = f32::from(bounds.origin.y);
                for w in &wires {
                    let p0 = point(px(ox + w.from.0), px(oy + w.from.1));
                    let p3 = point(px(ox + w.to.0), px(oy + w.to.1));
                    let dx = (w.to.0 - w.from.0) * 0.45;
                    let c1 = point(px(ox + w.from.0 + dx), px(oy + w.from.1));
                    let c2 = point(px(ox + w.to.0 - dx), px(oy + w.to.1));

                    let mut stroke = PathBuilder::stroke(px(w.width));
                    stroke = match w.style {
                        WireStyle::Solid => stroke,
                        WireStyle::Dashed => stroke.dash_array(&[px(7.0), px(5.0)]),
                        WireStyle::Dotted => stroke.dash_array(&[px(2.5), px(4.5)]),
                    };
                    stroke.move_to(p0);
                    stroke.cubic_bezier_to(p3, c1, c2);
                    if let Ok(path) = stroke.build() {
                        window.paint_path(path, w.color);
                    }

                    if w.arrow {
                        paint_arrowhead(window, c2, p3, w.color);
                    }
                    if w.blocked_mark {
                        paint_blocked_cross(window, p3, w.color);
                    }
                }
            },
        )
        .size_full(),
    )
}

fn paint_arrowhead(
    window: &mut gpui::Window,
    prev: Point<Pixels>,
    tip: Point<Pixels>,
    color: Hsla,
) {
    let dx = f32::from(tip.x) - f32::from(prev.x);
    let dy = f32::from(tip.y) - f32::from(prev.y);
    let len = dx.hypot(dy);
    if len < 0.001 {
        return;
    }
    let ux = dx / len;
    let uy = dy / len;
    let back = 8.5;
    let half_w = 4.2;

    let bx = f32::from(tip.x) - ux * back;
    let by = f32::from(tip.y) - uy * back;
    let left = point(px(bx - uy * half_w), px(by + ux * half_w));
    let right = point(px(bx + uy * half_w), px(by - ux * half_w));

    let mut fill = PathBuilder::fill();
    fill.move_to(tip);
    fill.line_to(left);
    fill.line_to(right);
    fill.close();
    if let Ok(path) = fill.build() {
        window.paint_path(path, color);
    }
}

fn paint_blocked_cross(window: &mut gpui::Window, center: Point<Pixels>, color: Hsla) {
    let cx = f32::from(center.x);
    let cy = f32::from(center.y);
    let r = 6.0_f32;
    let mut s1 = PathBuilder::stroke(px(2.2));
    s1.move_to(point(px(cx - r), px(cy - r)));
    s1.line_to(point(px(cx + r), px(cy + r)));
    if let Ok(p) = s1.build() {
        window.paint_path(p, color);
    }
    let mut s2 = PathBuilder::stroke(px(2.2));
    s2.move_to(point(px(cx - r), px(cy + r)));
    s2.line_to(point(px(cx + r), px(cy - r)));
    if let Ok(p) = s2.build() {
        window.paint_path(p, color);
    }
}

// ============================================================================
// Minimalist Zed-Style Visual Controls & Meters
// ============================================================================

/// Clean Zed-style subtle pill tag.
#[must_use]
pub fn tag(text: impl Into<SharedString>, color: impl Into<Hsla>) -> Div {
    let c = color.into();
    div()
        .px(px(7.0))
        .py(px(2.0))
        .rounded(px(4.0))
        .bg(c.opacity(0.14))
        .text_size(px(11.0))
        .font_weight(FontWeight::MEDIUM)
        .text_color(c)
        .child(text.into())
}

/// Crisp math symbol span rendered with bundled `DejaVu` Sans (complete Greek & math coverage).
#[must_use]
pub fn math_sym(sym: &'static str, size: f32, color: impl Into<Hsla>) -> Div {
    div()
        .font_family("DejaVu Sans")
        .text_size(px(size))
        .text_color(color.into())
        .child(sym)
}

/// Crisp superscript notation (`J−` or `J+`) built with GPUI layout rather than missing Unicode superscripts.
#[must_use]
pub fn sup_symbol(base: &'static str, sup: &'static str, size: f32, color: impl Into<Hsla>) -> Div {
    let c = color.into();
    div()
        .flex()
        .flex_row()
        .items_start()
        .child(
            div()
                .text_size(px(size))
                .font_weight(FontWeight::SEMIBOLD)
                .text_color(c)
                .child(base),
        )
        .child(
            div()
                .font_family("DejaVu Sans")
                .mt(px(-2.0))
                .text_size(px(size * 0.78))
                .font_weight(FontWeight::BOLD)
                .text_color(c)
                .child(sup),
        )
}

/// Crisp pill tag for causal light cone badges (`J− causes: N`, `J+ effects: N`).
#[must_use]
pub fn cone_tag(
    sign: &'static str,
    suffix: impl Into<SharedString>,
    color: impl Into<Hsla>,
) -> Div {
    let c = color.into();
    div()
        .px(px(7.0))
        .py(px(2.0))
        .rounded(px(4.0))
        .bg(c.opacity(0.14))
        .flex()
        .flex_row()
        .items_center()
        .gap(px(4.0))
        .child(sup_symbol("J", sign, 11.0, c))
        .child(
            div()
                .text_size(px(11.0))
                .font_weight(FontWeight::MEDIUM)
                .text_color(c)
                .child(suffix.into()),
        )
}

/// Crisp floating label placed cleanly along a Bézier wire.
#[must_use]
pub fn wire_label(
    x: f32,
    y: f32,
    w: f32,
    text: impl Into<SharedString>,
    color: impl Into<Hsla>,
) -> Div {
    let c = color.into();
    div()
        .absolute()
        .left(px(x - w * 0.5))
        .top(px(y - 11.0))
        .w(px(w))
        .flex()
        .justify_center()
        .child(
            div()
                .px(px(8.0))
                .py(px(2.0))
                .rounded(px(10.0))
                .bg(rgb(ZED_CHROME))
                .border_1()
                .border_color(c.opacity(0.45))
                .text_size(px(11.0))
                .font_weight(FontWeight::MEDIUM)
                .text_color(c)
                .child(text.into()),
        )
}

/// Proportional minimalist wattage bar (pure calm horizontal fill, zero visual noise).
#[must_use]
pub fn power_bar(watts: u32, max_watts: u32, fill_color: impl Into<Hsla>, track_w: f32) -> Div {
    let fill_color = fill_color.into();
    let ratio = if max_watts == 0 {
        0.0
    } else {
        let clamped = watts.min(max_watts);
        let pct_thousandths = clamped
            .saturating_mul(1000)
            .checked_div(max_watts)
            .unwrap_or(0);
        let pct_u16 = u16::try_from(pct_thousandths).unwrap_or(1000);
        f32::from(pct_u16) / 1000.0
    };
    let fill_w = (track_w * ratio).max(if watts > 0 { 4.0 } else { 0.0 });

    div()
        .w(px(track_w))
        .h(px(6.0))
        .rounded(px(3.0))
        .bg(rgb(ZED_CHROME))
        .overflow_hidden()
        .child(div().h_full().w(px(fill_w)).rounded(px(3.0)).bg(fill_color))
}

/// Tactile Zed-style inline toggle pill placed directly on an agent node or wire.
#[must_use]
pub fn switch_pill(
    id: impl Into<ElementId>,
    label: impl Into<SharedString>,
    on: bool,
    accent: impl Into<Hsla>,
) -> Stateful<Div> {
    let accent = accent.into();
    div()
        .id(id)
        .px(px(9.0))
        .py(px(5.0))
        .rounded(px(6.0))
        .cursor_pointer()
        .border_1()
        .border_color(if on {
            accent.opacity(0.65)
        } else {
            rgb(ZED_BORDER_STRONG).into()
        })
        .bg(if on {
            accent.opacity(0.14)
        } else {
            rgb(ZED_CHROME).into()
        })
        .hover(|s| s.bg(rgb(ZED_SURFACE_HOVER)))
        .flex()
        .flex_row()
        .items_center()
        .justify_between()
        .gap(px(8.0))
        .child(
            div()
                .flex()
                .flex_row()
                .items_center()
                .gap(px(6.0))
                .child(div().w(px(7.0)).h(px(7.0)).rounded(px(4.0)).bg(if on {
                    accent
                } else {
                    rgb(ZED_TEXT_SUBTLE).into()
                }))
                .child(
                    div()
                        .text_size(px(12.0))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(if on {
                            rgb(ZED_TEXT)
                        } else {
                            rgb(ZED_TEXT_MUTED)
                        })
                        .child(label.into()),
                ),
        )
}

/// Subtle ghost button used in Zed top/bottom bars.
#[must_use]
pub fn ghost_button(
    id: impl Into<ElementId>,
    label: impl Into<SharedString>,
    active: bool,
    accent: impl Into<Hsla>,
) -> Stateful<Div> {
    let accent = accent.into();
    div()
        .id(id)
        .px(px(10.0))
        .py(px(5.0))
        .rounded(px(5.0))
        .cursor_pointer()
        .border_1()
        .border_color(if active {
            accent.opacity(0.55)
        } else {
            rgb(ZED_BORDER).into()
        })
        .bg(if active {
            accent.opacity(0.14)
        } else {
            gpui::transparent_black()
        })
        .hover(|s| s.bg(rgb(ZED_SURFACE_HOVER)))
        .text_size(px(12.0))
        .font_weight(FontWeight::MEDIUM)
        .text_color(if active {
            accent
        } else {
            rgb(ZED_TEXT_MUTED).into()
        })
        .child(label.into())
}

/// Primary Zed-blue action button (for "Next →").
#[must_use]
pub fn primary_button(id: impl Into<ElementId>, label: impl Into<SharedString>) -> Stateful<Div> {
    let blue: Hsla = rgb(ZED_BLUE).into();
    div()
        .id(id)
        .px(px(12.0))
        .py(px(5.0))
        .rounded(px(5.0))
        .cursor_pointer()
        .bg(blue.opacity(0.20))
        .border_1()
        .border_color(blue.opacity(0.65))
        .hover(|s| s.bg(blue.opacity(0.30)))
        .text_size(px(12.0))
        .font_weight(FontWeight::SEMIBOLD)
        .text_color(rgb(ZED_TEXT))
        .child(label.into())
}
