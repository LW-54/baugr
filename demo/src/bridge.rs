//! Bidirectional host bridge (`postMessage` + URL `#step-NN` / `?embedded=1`) for Interactive Paper mode.
//!
//! - On WebAssembly (`wasm32`): parses initial `#step-NN` / `?step=NN&preset=...&embedded=1`,
//!   listens for parent `postMessage({ type: "baugr:goto", step, preset })`, and posts
//!   `{ type: "baugr:step-changed" | "baugr:focus-paper", step }` back to the paper host shell.
//! - On native desktop: cleanly provides standalone defaults with zero web dependencies.

use crate::tutorial::ChapterId;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeCommand {
    pub step: ChapterId,
    pub preset: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartupConfig {
    pub initial_step: ChapterId,
    pub initial_preset: Option<String>,
    pub embedded: bool,
}

#[cfg(target_family = "wasm")]
pub type CommandReceiver = async_channel::Receiver<BridgeCommand>;

#[cfg(not(target_family = "wasm"))]
pub struct CommandReceiver;

#[must_use]
pub fn read_startup_config() -> StartupConfig {
    #[cfg(target_family = "wasm")]
    {
        let mut step = ChapterId::OnePromise;
        let mut preset = None;
        let mut embedded = false;

        if let Some(win) = web_sys::window() {
            let loc = win.location();
            if let Ok(search) = loc.search() {
                for pair in search.trim_start_matches('?').split('&') {
                    if let Some((k, v)) = pair.split_once('=') {
                        match k {
                            "embedded" if v == "1" || v == "true" => embedded = true,
                            "step" => {
                                if let Some(ch) = ChapterId::from_code(v) {
                                    step = ch;
                                }
                            }
                            "preset" if !v.is_empty() => preset = Some(v.to_owned()),
                            _ => {}
                        }
                    }
                }
            }
            if let Ok(hash) = loc.hash() {
                let raw = hash.trim_start_matches('#');
                let code = raw.strip_prefix("step-").unwrap_or(raw);
                if let Some(ch) = ChapterId::from_code(code) {
                    step = ch;
                }
            }
        }

        StartupConfig {
            initial_step: step,
            initial_preset: preset,
            embedded,
        }
    }

    #[cfg(not(target_family = "wasm"))]
    {
        StartupConfig {
            initial_step: ChapterId::OnePromise,
            initial_preset: None,
            embedded: false,
        }
    }
}

#[must_use]
pub fn install_message_listener() -> Option<CommandReceiver> {
    #[cfg(target_family = "wasm")]
    {
        use wasm_bindgen::{JsCast, JsValue, closure::Closure};

        let win = web_sys::window()?;
        let (tx, rx) = async_channel::unbounded::<BridgeCommand>();

        let cb =
            Closure::<dyn FnMut(web_sys::MessageEvent)>::new(move |ev: web_sys::MessageEvent| {
                let data = ev.data();
                let Ok(kind) = js_sys::Reflect::get(&data, &JsValue::from_str("type")) else {
                    return;
                };
                if kind.as_string().as_deref() != Some("baugr:goto") {
                    return;
                }
                let Ok(step_val) = js_sys::Reflect::get(&data, &JsValue::from_str("step")) else {
                    return;
                };
                let Some(step_str) = step_val.as_string() else {
                    return;
                };
                let Some(step) = ChapterId::from_code(&step_str) else {
                    return;
                };
                let preset = js_sys::Reflect::get(&data, &JsValue::from_str("preset"))
                    .ok()
                    .and_then(|v| v.as_string())
                    .filter(|s| !s.is_empty());
                let _ = tx.try_send(BridgeCommand { step, preset });
            });

        let _ = win.add_event_listener_with_callback("message", cb.as_ref().unchecked_ref());
        cb.forget();
        Some(rx)
    }

    #[cfg(not(target_family = "wasm"))]
    {
        None
    }
}

pub fn notify_host_step(step: ChapterId, focus_paper: bool, embedded: bool) {
    #[cfg(target_family = "wasm")]
    {
        use wasm_bindgen::JsValue;

        let Some(win) = web_sys::window() else {
            return;
        };
        if embedded {
            if let Ok(Some(parent)) = win.parent() {
                let obj = js_sys::Object::new();
                let kind = if focus_paper {
                    "baugr:focus-paper"
                } else {
                    "baugr:step-changed"
                };
                let _ = js_sys::Reflect::set(
                    &obj,
                    &JsValue::from_str("type"),
                    &JsValue::from_str(kind),
                );
                let _ = js_sys::Reflect::set(
                    &obj,
                    &JsValue::from_str("step"),
                    &JsValue::from_str(step.number()),
                );
                let _ = parent.post_message(&obj, "*");
            }
        } else {
            let _ = win.location().set_hash(&format!("step-{}", step.number()));
        }
    }

    #[cfg(not(target_family = "wasm"))]
    {
        let _ = (step, focus_paper, embedded);
    }
}
