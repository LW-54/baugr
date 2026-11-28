//! Baugr Interactive Microgrid Studio & Philosophical Tutorial (GPUI 0.2.2).
//!
//! Run with: `just demo` (or `nix develop .#ui -c cargo run --manifest-path demo/Cargo.toml --release`).

mod app;
mod grid;
mod tutorial;
mod ui_agent;

use app::{
    ClearSelection, CloseWindow, MicrogridStudio, NextChapter, PrevChapter, ResetChapter,
    ToggleXray,
};
use gpui::{
    App, Application, Bounds, KeyBinding, TitlebarOptions, WindowBounds, WindowOptions, prelude::*,
    px, size,
};

fn main() {
    Application::new().run(|cx: &mut App| {
        let bounds = Bounds::centered(None, size(px(1480.0), px(920.0)), cx);

        cx.bind_keys([
            KeyBinding::new("]", NextChapter, None),
            KeyBinding::new("[", PrevChapter, None),
            KeyBinding::new("x", ToggleXray, None),
            KeyBinding::new("r", ResetChapter, None),
            KeyBinding::new("escape", ClearSelection, None),
            KeyBinding::new("ctrl-w", CloseWindow, None),
            KeyBinding::new("cmd-w", CloseWindow, None),
        ]);

        cx.on_window_closed(|cx| {
            if cx.windows().is_empty() {
                cx.quit();
            }
        })
        .detach();

        let opened = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                window_min_size: Some(size(px(1120.0), px(680.0))),
                titlebar: Some(TitlebarOptions {
                    title: Some(
                        "Baugr · Autonomous Microgrid Studio (UI = Agent::UiConsole)".into(),
                    ),
                    ..Default::default()
                }),
                app_id: Some(String::from("dev.baugr.microgrid-studio")),
                ..Default::default()
            },
            |window, cx| cx.new(|cx| MicrogridStudio::new(window, cx)),
        );

        if let Err(err) = opened {
            eprintln!("failed to open Baugr Microgrid Studio window: {err}");
            cx.quit();
            return;
        }
        cx.activate(true);
    });
}
