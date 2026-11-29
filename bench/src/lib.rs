//! Shared benchmark workloads and WASM inspection entrypoints for `baugr`.

pub mod workloads;

#[cfg(target_arch = "wasm32")]
mod wasm_exports {
    use core::hint::black_box;

    use baugr::project_sst;

    use crate::workloads;

    #[unsafe(no_mangle)]
    pub extern "C" fn wasm_microgrid_resolve(fault_mode: u32) -> u32 {
        let w = workloads::build_microgrid();
        let res = match w.graph.resolve(|obs, p| {
            if fault_mode != 0 && *obs == w.toggle_observer && p.id() == w.root_probe {
                false
            } else {
                true
            }
        }) {
            Ok(r) => r,
            Err(_) => return 0,
        };
        black_box(u32::from(res.is_active(w.sink_probe)))
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn wasm_fleet150_resolve(fault_mode: u32) -> u32 {
        let w = workloads::build_fleet_str(15);
        let res = match w.graph.resolve(|obs, p| {
            !(fault_mode != 0 && *obs == w.toggle_observer && p.id() == w.root_probe)
        }) {
            Ok(r) => r,
            Err(_) => return 0,
        };
        black_box(u32::from(res.is_active(w.sink_probe)))
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn wasm_fleet150_project_sst() -> u32 {
        let w = workloads::build_fleet_str(15);
        let sst = project_sst(&w.graph);
        black_box(sst.edges().len() as u32)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn wasm_wide256_resolve() -> u32 {
        let w = workloads::build_wide_hub(256);
        let res = match w.graph.resolve_optimistic() {
            Ok(r) => r,
            Err(_) => return 0,
        };
        black_box(u32::from(res.is_active(w.sink_probe)))
    }
}
