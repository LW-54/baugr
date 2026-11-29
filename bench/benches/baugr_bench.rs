//! Statistical wall-clock & exact heap-allocation benchmark suite for `baugr` v0.8.0.

#![cfg(not(target_arch = "wasm32"))]

use baugr::{SstNode, project_sst};
use baugr_bench::workloads;
use divan::{AllocProfiler, Bencher, black_box};

#[global_allocator]
static ALLOC: AllocProfiler = AllocProfiler::system();

fn main() {
    divan::main();
}

// ── 1. Phase Breakdown across Microgrid (24P), Fleet (154P, 404P), Stress (1004P) ──

#[divan::bench_group(name = "01_phase_breakdown")]
mod phase_breakdown {
    use super::*;

    const SCALES: &[(&str, usize)] = &[
        ("microgrid_24p", 0),
        ("fleet_154p", 15),
        ("fleet_404p", 40),
        ("stress_1004p", 100),
    ];

    fn make_scale(hosts: usize) -> workloads::BuiltWorkload<&'static str> {
        if hosts == 0 {
            workloads::build_microgrid()
        } else {
            workloads::build_fleet_str(hosts)
        }
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn build(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        bencher.bench(|| black_box(make_scale(hosts)));
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn chamber_map(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        let w = make_scale(hosts);
        bencher.bench(|| black_box(w.graph.chamber_map()));
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn stratify(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        let w = make_scale(hosts);
        bencher.bench(|| black_box(w.graph.stratify().unwrap()));
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn resolve_sweep(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        let w = make_scale(hosts);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn lint(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        let w = make_scale(hosts);
        bencher.bench(|| black_box(w.graph.lint()));
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn project_sst_phase(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        let w = make_scale(hosts);
        bencher.bench(|| black_box(project_sst(&w.graph)));
    }

    #[divan::bench(args = SCALES, sample_count = 40)]
    fn causal_cones(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        let w = make_scale(hosts);
        let sst = project_sst(&w.graph);
        let root = SstNode::Promise(w.root_probe);
        let sink = SstNode::Promise(w.sink_probe);
        bencher.bench(|| {
            let fwd = sst.forward_causal_cone(&root);
            let rev = sst.reverse_causal_cone(&sink);
            black_box((fwd.len(), rev.len()))
        });
    }

    #[divan::bench(args = SCALES, sample_count = 20)]
    fn oneshot_ci_pipeline(bencher: Bencher, &(_, hosts): &(&str, usize)) {
        bencher.bench(|| {
            let w = make_scale(hosts);
            black_box(workloads::run_ci_pipeline(&w))
        });
    }
}

// ── 2. Full Scaling Ladder (154P -> 2,004P) ──────────────────────────────────

#[divan::bench_group(name = "02_scaling_ladder")]
mod scaling_ladder {
    use super::*;

    #[divan::bench(args = [15, 40, 100, 200], sample_count = 15)]
    fn fleet_resolve_sweep(bencher: Bencher, n_hosts: usize) {
        let w = workloads::build_fleet_str(n_hosts);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(args = [15, 40, 100, 200], sample_count = 10)]
    fn fleet_oneshot_ci(bencher: Bencher, n_hosts: usize) {
        bencher.bench(|| {
            let w = workloads::build_fleet_str(n_hosts);
            black_box(workloads::run_ci_pipeline(&w))
        });
    }
}

// ── 3. Structural Corner Cases ───────────────────────────────────────────────

#[divan::bench_group(name = "03_corner_cases")]
mod corner_cases {
    use super::*;

    #[divan::bench(args = [32, 128, 512], sample_count = 25)]
    fn chain_resolve(bencher: Bencher, n: usize) {
        let w = workloads::build_chain(n);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(args = [32, 128, 512], sample_count = 20)]
    fn chain_project_sst(bencher: Bencher, n: usize) {
        let w = workloads::build_chain(n);
        bencher.bench(|| black_box(project_sst(&w.graph)));
    }

    #[divan::bench(args = [64, 256, 1024], sample_count = 15)]
    fn wide_hub_resolve(bencher: Bencher, n_leaves: usize) {
        let w = workloads::build_wide_hub(n_leaves);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(args = [64, 256], sample_count = 15)]
    fn wide_hub_project_sst(bencher: Bencher, n_leaves: usize) {
        let w = workloads::build_wide_hub(n_leaves);
        bencher.bench(|| black_box(project_sst(&w.graph)));
    }

    #[divan::bench(args = [4, 16, 64], sample_count = 30)]
    fn deep_chambers_chamber_map(bencher: Bencher, depth: usize) {
        let w = workloads::build_deep_chambers(depth, 2);
        bencher.bench(|| black_box(w.graph.chamber_map()));
    }

    #[divan::bench(args = [4, 16, 64], sample_count = 25)]
    fn deep_chambers_resolve(bencher: Bencher, depth: usize) {
        let w = workloads::build_deep_chambers(depth, 2);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }
}

// ── 4. Agent Key Type Isolation (Identical 254-Promise Fleet: u32 vs &str vs String) ──

#[divan::bench_group(name = "04_key_types_fleet254p")]
mod key_types {
    use super::*;

    const HOSTS: usize = 25; // 254 promises, 154 agents

    #[divan::bench(sample_count = 30)]
    fn build_u32(bencher: Bencher) {
        bencher.bench(|| black_box(workloads::build_fleet_u32(HOSTS)));
    }

    #[divan::bench(sample_count = 30)]
    fn build_static_str(bencher: Bencher) {
        bencher.bench(|| black_box(workloads::build_fleet_str(HOSTS)));
    }

    #[divan::bench(sample_count = 30)]
    fn build_owned_string(bencher: Bencher) {
        bencher.bench(|| black_box(workloads::build_fleet_string(HOSTS)));
    }

    #[divan::bench(sample_count = 30)]
    fn resolve_u32(bencher: Bencher) {
        let w = workloads::build_fleet_u32(HOSTS);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(sample_count = 30)]
    fn resolve_static_str(bencher: Bencher) {
        let w = workloads::build_fleet_str(HOSTS);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(sample_count = 30)]
    fn resolve_owned_string(bencher: Bencher) {
        let w = workloads::build_fleet_string(HOSTS);
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_sweep(fault))
        });
    }

    #[divan::bench(sample_count = 25)]
    fn lint_u32(bencher: Bencher) {
        let w = workloads::build_fleet_u32(HOSTS);
        bencher.bench(|| black_box(w.graph.lint()));
    }

    #[divan::bench(sample_count = 25)]
    fn lint_static_str(bencher: Bencher) {
        let w = workloads::build_fleet_str(HOSTS);
        bencher.bench(|| black_box(w.graph.lint()));
    }

    #[divan::bench(sample_count = 25)]
    fn lint_owned_string(bencher: Bencher) {
        let w = workloads::build_fleet_string(HOSTS);
        bencher.bench(|| black_box(w.graph.lint()));
    }

    #[divan::bench(sample_count = 25)]
    fn project_sst_u32(bencher: Bencher) {
        let w = workloads::build_fleet_u32(HOSTS);
        bencher.bench(|| black_box(project_sst(&w.graph)));
    }

    #[divan::bench(sample_count = 25)]
    fn project_sst_static_str(bencher: Bencher) {
        let w = workloads::build_fleet_str(HOSTS);
        bencher.bench(|| black_box(project_sst(&w.graph)));
    }

    #[divan::bench(sample_count = 25)]
    fn project_sst_owned_string(bencher: Bencher) {
        let w = workloads::build_fleet_string(HOSTS);
        bencher.bench(|| black_box(project_sst(&w.graph)));
    }
}

// ── Group 5: Pre-Compiled Graph Sweeps (`CompiledGraph::compile` + `resolve`) ──

#[divan::bench_group(name = "05_compiled_sweeps")]
mod compiled_sweeps {
    use super::*;

    #[divan::bench(args = [("microgrid_24p", 0usize), ("fleet_154p", 15), ("fleet_404p", 40), ("stress_1004p", 100)], sample_count = 30)]
    fn compile_only(bencher: Bencher, (_label, hosts): (&str, usize)) {
        let w = if hosts == 0 {
            workloads::build_microgrid()
        } else {
            workloads::build_fleet_str(hosts)
        };
        bencher.bench(|| black_box(w.graph.compile().expect("acyclic")));
    }

    #[divan::bench(args = [("microgrid_24p", 0usize), ("fleet_154p", 15), ("fleet_404p", 40), ("stress_1004p", 100)], sample_count = 40)]
    fn compiled_resolve_sweep(bencher: Bencher, (_label, hosts): (&str, usize)) {
        let w = if hosts == 0 {
            workloads::build_microgrid()
        } else {
            workloads::build_fleet_str(hosts)
        };
        let compiled = w.graph.compile().expect("acyclic");
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_compiled_sweep(&compiled, fault))
        });
    }

    #[divan::bench(args = [15usize, 40, 100, 200], sample_count = 30)]
    fn compiled_fleet_ladder(bencher: Bencher, hosts: usize) {
        let w = workloads::build_fleet_str(hosts);
        let compiled = w.graph.compile().expect("acyclic");
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_compiled_sweep(&compiled, fault))
        });
    }

    #[divan::bench(args = [64usize, 256, 1024], sample_count = 25)]
    fn compiled_wide_hub(bencher: Bencher, n: usize) {
        let w = workloads::build_wide_hub(n);
        let compiled = w.graph.compile().expect("acyclic");
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_compiled_sweep(&compiled, fault))
        });
    }

    #[divan::bench(sample_count = 40)]
    fn compiled_resolve_u32(bencher: Bencher) {
        let w = workloads::build_fleet_u32(25);
        let compiled = w.graph.compile().expect("acyclic");
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_compiled_sweep(&compiled, fault))
        });
    }

    #[divan::bench(sample_count = 40)]
    fn compiled_resolve_static_str(bencher: Bencher) {
        let w = workloads::build_fleet_str(25);
        let compiled = w.graph.compile().expect("acyclic");
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_compiled_sweep(&compiled, fault))
        });
    }

    #[divan::bench(sample_count = 40)]
    fn compiled_resolve_owned_string(bencher: Bencher) {
        let w = workloads::build_fleet_string(25);
        let compiled = w.graph.compile().expect("acyclic");
        let mut fault = false;
        bencher.bench_local(|| {
            fault = !fault;
            black_box(w.resolve_compiled_sweep(&compiled, fault))
        });
    }
}
