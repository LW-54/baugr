//! Baugr Interactive Microgrid Studio & Philosophical Tutorial (GPUI native + WebAssembly).
//!
//! - Native desktop: `just demo`
//! - WebAssembly (`gpui_web`): `just demo-web` (or automatically deployed to GitHub Pages)

#![cfg_attr(target_family = "wasm", no_main)]

mod app;
mod bridge;
mod diagram;
mod grid;
mod tutorial;
mod ui_agent;

use std::borrow::Cow;

use app::{
    ClearSelection, CloseWindow, MicrogridStudio, NextChapter, PrevChapter, ResetChapter,
    ToggleInspector, ToggleXray,
};
use gpui::{
    App, Bounds, KeyBinding, TitlebarOptions, WindowBounds, WindowOptions, prelude::*, px, size,
};

fn load_studio_fonts(cx: &App) -> bool {
    let fonts = vec![
        Cow::Borrowed(include_bytes!("../assets/fonts/IBMPlexSans-Regular.ttf").as_slice()),
        Cow::Borrowed(include_bytes!("../assets/fonts/IBMPlexSans-SemiBold.ttf").as_slice()),
        Cow::Borrowed(include_bytes!("../assets/fonts/IBMPlexSans-Bold.ttf").as_slice()),
        Cow::Borrowed(include_bytes!("../assets/fonts/DejaVuSans.ttf").as_slice()),
    ];
    if let Err(err) = cx.text_system().add_fonts(fonts) {
        #[cfg(target_family = "wasm")]
        web_sys::console::error_1(&format!("failed to load Baugr studio fonts: {err:#}").into());
        #[cfg(not(target_family = "wasm"))]
        eprintln!("failed to load Baugr studio fonts: {err:#}");
        return false;
    }
    true
}

fn run_studio() {
    #[cfg(target_family = "wasm")]
    let app = gpui_platform::single_threaded_web();
    #[cfg(not(target_family = "wasm"))]
    let app = gpui_platform::application();

    app.run(|cx: &mut App| {
        if !load_studio_fonts(cx) {
            return;
        }

        let bounds = Bounds::centered(None, size(px(1360.0), px(880.0)), cx);

        cx.bind_keys([
            KeyBinding::new("]", NextChapter, None),
            KeyBinding::new("[", PrevChapter, None),
            KeyBinding::new("i", ToggleInspector, None),
            KeyBinding::new("x", ToggleXray, None),
            KeyBinding::new("r", ResetChapter, None),
            KeyBinding::new("escape", ClearSelection, None),
            KeyBinding::new("ctrl-w", CloseWindow, None),
            KeyBinding::new("cmd-w", CloseWindow, None),
        ]);

        cx.on_window_closed(|cx, _| {
            if cx.windows().is_empty() {
                cx.quit();
            }
        })
        .detach();

        let opened = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                window_min_size: Some(size(px(640.0), px(520.0))),
                titlebar: Some(TitlebarOptions {
                    title: Some("Baugr · Interactive Promise Theory Studio".into()),
                    ..Default::default()
                }),
                app_id: Some(String::from("dev.baugr.microgrid-studio")),
                ..Default::default()
            },
            |window, cx| cx.new(|cx| MicrogridStudio::new(window, cx)),
        );

        if let Err(err) = opened {
            #[cfg(target_family = "wasm")]
            web_sys::console::error_1(
                &format!("failed to open Baugr Microgrid Studio window: {err:#}").into(),
            );
            #[cfg(not(target_family = "wasm"))]
            eprintln!("failed to open Baugr Microgrid Studio window: {err:#}");
            cx.quit();
            return;
        }
        cx.activate(true);
    });
}

#[cfg(not(target_family = "wasm"))]
fn main() {
    run_studio();
}

#[cfg(target_family = "wasm")]
#[wasm_bindgen::prelude::wasm_bindgen(start)]
pub fn start() {
    gpui_platform::web_init();
    run_studio();
}
