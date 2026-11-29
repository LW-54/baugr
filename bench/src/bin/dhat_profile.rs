//! Exact heap call-site attribution via `dhat-rs`.
//!
//! Pre-builds the workload BEFORE activating the DHAT profiler (except for `build`),
//! so reported allocations reflect strictly the isolated hot phase.

#![cfg(not(target_arch = "wasm32"))]

use std::env;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::ExitCode;

use baugr::{SstNode, project_sst};
use baugr_bench::workloads;

#[global_allocator]
static ALLOC: dhat::Alloc = dhat::Alloc;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: dhat_profile <workload> <phase> [json_out]");
        return ExitCode::FAILURE;
    }
    let workload = args[1].as_str();
    let phase = args[2].as_str();
    let out_path = args.get(3).map(PathBuf::from);

    let make_profiler = || {
        let mut b = dhat::Profiler::builder();
        if let Some(ref p) = out_path {
            b = b.file_name(p.clone());
        }
        b.build()
    };

    match (workload, phase) {
        ("fleet150", "build") => {
            let _prof = make_profiler();
            let w = black_box(workloads::build_fleet_str(15));
            drop(w);
        }
        ("fleet150", "resolve") => {
            let w = workloads::build_fleet_str(15);
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        ("fleet150", "compiled_resolve") => {
            let w = workloads::build_fleet_str(15);
            let compiled = w.graph.compile().expect("acyclic");
            let _prof = make_profiler();
            let res = black_box(w.resolve_compiled_sweep(&compiled, false));
            drop(res);
        }
        ("fleet250_u32", "compiled_resolve") => {
            let w = workloads::build_fleet_u32(25);
            let compiled = w.graph.compile().expect("acyclic");
            let _prof = make_profiler();
            let res = black_box(w.resolve_compiled_sweep(&compiled, false));
            drop(res);
        }
        ("fleet250_string", "compiled_resolve") => {
            let w = workloads::build_fleet_string(25);
            let compiled = w.graph.compile().expect("acyclic");
            let _prof = make_profiler();
            let res = black_box(w.resolve_compiled_sweep(&compiled, false));
            drop(res);
        }
        ("microgrid", "compiled_resolve") => {
            let w = workloads::build_microgrid();
            let compiled = w.graph.compile().expect("acyclic");
            let _prof = make_profiler();
            let res = black_box(w.resolve_compiled_sweep(&compiled, false));
            drop(res);
        }
        ("fleet150", "stratify") => {
            let w = workloads::build_fleet_str(15);
            let _prof = make_profiler();
            let s = black_box(w.graph.stratify().unwrap());
            drop(s);
        }
        ("fleet150", "lint") => {
            let w = workloads::build_fleet_str(15);
            let _prof = make_profiler();
            let d = black_box(w.graph.lint());
            drop(d);
        }
        ("fleet150", "project_sst") => {
            let w = workloads::build_fleet_str(15);
            let _prof = make_profiler();
            let sst = black_box(project_sst(&w.graph));
            drop(sst);
        }
        ("fleet150", "cones") => {
            let w = workloads::build_fleet_str(15);
            let sst = project_sst(&w.graph);
            let root = SstNode::Promise(w.root_probe);
            let sink = SstNode::Promise(w.sink_probe);
            let _prof = make_profiler();
            let fwd = black_box(sst.forward_causal_cone(&root));
            let rev = black_box(sst.reverse_causal_cone(&sink));
            drop((fwd, rev));
        }
        ("fleet400", "resolve") => {
            let w = workloads::build_fleet_str(40);
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        ("fleet250_u32", "resolve") => {
            let w = workloads::build_fleet_u32(25);
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        ("fleet250_str", "resolve") => {
            let w = workloads::build_fleet_str(25);
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        ("fleet250_string", "resolve") => {
            let w = workloads::build_fleet_string(25);
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        ("wide256", "resolve") => {
            let w = workloads::build_wide_hub(256);
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        ("microgrid", "resolve") => {
            let w = workloads::build_microgrid();
            let _prof = make_profiler();
            let res = black_box(w.resolve_sweep(false));
            drop(res);
        }
        _ => {
            eprintln!("unsupported (workload, phase): ({workload}, {phase})");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
