//! Clean, zero-harness-noise executable for Valgrind Callgrind/Cachegrind,
//! `cargo-show-asm`, `rustc -C remark`, `cargo-llvm-lines`, and `hyperfine`.

use std::env;
use std::hint::black_box;
use std::process::ExitCode;

use baugr::{SstNode, project_sst};
use baugr_bench::workloads::{self, BuiltWorkload};

#[inline(never)]
fn run_resolve_str(w: &BuiltWorkload<&'static str>, iters: usize) -> usize {
    let mut active = 0usize;
    for i in 0..iters {
        let res = black_box(w.resolve_sweep(i % 2 == 1));
        active += usize::from(res.is_active(w.sink_probe));
    }
    active
}

#[inline(never)]
fn run_resolve_u32(w: &BuiltWorkload<u32>, iters: usize) -> usize {
    let mut active = 0usize;
    for i in 0..iters {
        let res = black_box(w.resolve_sweep(i % 2 == 1));
        active += usize::from(res.is_active(w.sink_probe));
    }
    active
}

#[inline(never)]
fn run_resolve_string(w: &BuiltWorkload<String>, iters: usize) -> usize {
    let mut active = 0usize;
    for i in 0..iters {
        let res = black_box(w.resolve_sweep(i % 2 == 1));
        active += usize::from(res.is_active(w.sink_probe));
    }
    active
}

#[inline(never)]
fn run_stratify_str(w: &BuiltWorkload<&'static str>, iters: usize) -> usize {
    let mut total = 0usize;
    for _ in 0..iters {
        let s = black_box(w.graph.stratify().expect("acyclic"));
        total += s.len();
    }
    total
}

#[inline(never)]
fn run_lint_str(w: &BuiltWorkload<&'static str>, iters: usize) -> usize {
    let mut total = 0usize;
    for _ in 0..iters {
        let d = black_box(w.graph.lint());
        total += d.len();
    }
    total
}

#[inline(never)]
fn run_project_sst_str(w: &BuiltWorkload<&'static str>, iters: usize) -> usize {
    let mut total = 0usize;
    for _ in 0..iters {
        let sst = black_box(project_sst(&w.graph));
        total += sst.edges().len();
    }
    total
}

#[inline(never)]
fn run_cones_str(w: &BuiltWorkload<&'static str>, iters: usize) -> usize {
    let sst = project_sst(&w.graph);
    let root = SstNode::Promise(w.root_probe);
    let sink = SstNode::Promise(w.sink_probe);
    let mut total = 0usize;
    for _ in 0..iters {
        let fwd = black_box(sst.forward_causal_cone(&root));
        let rev = black_box(sst.reverse_causal_cone(&sink));
        total += fwd.len() + rev.len();
    }
    total
}

#[inline(never)]
fn run_compiled_resolve_str(w: &BuiltWorkload<&'static str>, iters: usize) -> usize {
    let compiled = w.graph.compile().expect("acyclic");
    let mut active = 0usize;
    for i in 0..iters {
        let res = black_box(w.resolve_compiled_sweep(&compiled, i % 2 == 1));
        active += usize::from(res.is_active(w.sink_probe));
    }
    active
}

#[inline(never)]
fn run_compiled_resolve_u32(w: &BuiltWorkload<u32>, iters: usize) -> usize {
    let compiled = w.graph.compile().expect("acyclic");
    let mut active = 0usize;
    for i in 0..iters {
        let res = black_box(w.resolve_compiled_sweep(&compiled, i % 2 == 1));
        active += usize::from(res.is_active(w.sink_probe));
    }
    active
}

#[inline(never)]
fn run_compiled_resolve_string(w: &BuiltWorkload<String>, iters: usize) -> usize {
    let compiled = w.graph.compile().expect("acyclic");
    let mut active = 0usize;
    for i in 0..iters {
        let res = black_box(w.resolve_compiled_sweep(&compiled, i % 2 == 1));
        active += usize::from(res.is_active(w.sink_probe));
    }
    active
}

fn dispatch_str(w: &BuiltWorkload<&'static str>, phase: &str, iters: usize) -> usize {
    match phase {
        "chamber_map" => {
            let mut n = 0usize;
            for _ in 0..iters {
                n += black_box(w.graph.chamber_map()).len();
            }
            n
        }
        "stratify" => run_stratify_str(w, iters),
        "resolve" => run_resolve_str(w, iters),
        "compiled_resolve" => run_compiled_resolve_str(w, iters),
        "lint" => run_lint_str(w, iters),
        "project_sst" => run_project_sst_str(w, iters),
        "cones" => run_cones_str(w, iters),
        "oneshot" => {
            let mut n = 0usize;
            for _ in 0..iters {
                let (d, a, f, r) = black_box(workloads::run_ci_pipeline(w));
                n += d + usize::from(a) + f + r;
            }
            n
        }
        other => panic!("unknown phase: {other}"),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: profile_target <workload> <phase> <iters>");
        return ExitCode::FAILURE;
    }
    let workload = args[1].as_str();
    let phase = args[2].as_str();
    let iters: usize = args[3].parse().expect("iters must be usize");

    let checksum = match workload {
        "microgrid" => {
            if phase == "build" {
                (0..iters)
                    .map(|_| black_box(workloads::build_microgrid()).expected_promises)
                    .sum()
            } else {
                let w = workloads::build_microgrid();
                dispatch_str(&w, phase, iters)
            }
        }
        "fleet150" => {
            if phase == "build" {
                (0..iters)
                    .map(|_| black_box(workloads::build_fleet_str(15)).expected_promises)
                    .sum()
            } else {
                let w = workloads::build_fleet_str(15);
                dispatch_str(&w, phase, iters)
            }
        }
        "fleet400" => {
            if phase == "build" {
                (0..iters)
                    .map(|_| black_box(workloads::build_fleet_str(40)).expected_promises)
                    .sum()
            } else {
                let w = workloads::build_fleet_str(40);
                dispatch_str(&w, phase, iters)
            }
        }
        "stress1000" => {
            let w = workloads::build_fleet_str(100);
            dispatch_str(&w, phase, iters)
        }
        "fleet250_u32" => {
            let w = workloads::build_fleet_u32(25);
            match phase {
                "resolve" => run_resolve_u32(&w, iters),
                "compiled_resolve" => run_compiled_resolve_u32(&w, iters),
                "project_sst" => (0..iters)
                    .map(|_| black_box(project_sst(&w.graph)).edges().len())
                    .sum(),
                other => panic!("unsupported phase for u32: {other}"),
            }
        }
        "fleet250_str" => {
            let w = workloads::build_fleet_str(25);
            dispatch_str(&w, phase, iters)
        }
        "fleet250_string" => {
            let w = workloads::build_fleet_string(25);
            match phase {
                "resolve" => run_resolve_string(&w, iters),
                "compiled_resolve" => run_compiled_resolve_string(&w, iters),
                "project_sst" => (0..iters)
                    .map(|_| black_box(project_sst(&w.graph)).edges().len())
                    .sum(),
                other => panic!("unsupported phase for String: {other}"),
            }
        }
        "chain128" => {
            let w = workloads::build_chain(128);
            dispatch_str(&w, phase, iters)
        }
        "chain512" => {
            let w = workloads::build_chain(512);
            dispatch_str(&w, phase, iters)
        }
        "wide256" => {
            let w = workloads::build_wide_hub(256);
            dispatch_str(&w, phase, iters)
        }
        "deep64" => {
            let w = workloads::build_deep_chambers(64, 2);
            dispatch_str(&w, phase, iters)
        }
        other => panic!("unknown workload: {other}"),
    };

    println!("{workload} {phase} x{iters} checksum={checksum}");
    ExitCode::SUCCESS
}
