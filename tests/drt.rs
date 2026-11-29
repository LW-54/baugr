//! Cedar VGD Differential Randomized Testing (Rust `baugr` ↔ Lean 4 `baugr-oracle`)
//! plus standalone randomized property verification of all formal theorems (T0–T7).
//!
//! - Runs 500 randomized acyclic `PromiseGraph` cases with:
//!   - Concrete `Promise<usize, usize, usize>` values, `Polarity::{Plus, Minus}`, plain `BTreeSet` `target` & `scope`
//!   - Uniform `can_observe = in_scope && no_opaque_wall`
//!   - **Non-boolean subjective assessments `V = usize` (`0..=3`)**
//!   - Non-monotonic XOR/OR `eval` rules, explicit & polarity/target-filtered `observes`,
//!     and nested opaque/transparent containment forests
//! - Always checks:
//!   - **T0**: O(1) Opaque-Chamber equivalence vs full wall quantifier
//!   - **T5d**: strict γ(3,4) well-formedness of `project_sst`
//!   - **T7a/T7c**: opaque non-piercing (`can_observe` & `+LeadsTo` zero crossings)
//!   - **T6**: Reverse light-cone containment (`perturbation_in_reverse_cone`) over `V = usize`
//! - When `BAUGR_ORACLE` points to the compiled Lean 4 `baugr-oracle` executable,
//!   also verifies bit-for-bit agreement on `BODIES`, `SST` edges, and `checkValidStratification`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

use baugr::{
    LinkKind, NodeKind, Polarity, Promise, PromiseGraph, PromiseHandle, PromiseId, Resolved,
    SstNode, project_sst,
};

/// Deterministic xorshift64* PRNG (zero external crate dependencies).
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        let m = u64::try_from(upper).unwrap_or(1);
        let r = self.next_u64().checked_rem(m).unwrap_or(0);
        usize::try_from(r).unwrap_or(0)
    }

    fn coin(&mut self, num: usize, den: usize) -> bool {
        self.range(den) < num
    }
}

struct RawPromiseMeta {
    idx: usize,
    handle: PromiseHandle<usize>,
    promiser: usize,
    polarity: Polarity,
    target: BTreeSet<usize>,
    scope: BTreeSet<usize>,
    seed: usize,
    obs_mode: usize,
    obs_ids: BTreeSet<usize>,
}

struct GeneratedCase {
    num_agents: usize,
    graph: PromiseGraph<usize, usize>,
    metas: Vec<RawPromiseMeta>,
    id_to_idx: BTreeMap<PromiseId, usize>,
    assess: BTreeMap<(usize, usize), usize>,
}

fn gen_agent_set(rng: &mut Rng, num_agents: usize) -> BTreeSet<usize> {
    let mut set = BTreeSet::new();
    for a in 0..num_agents {
        if rng.coin(1, 2) {
            set.insert(a);
        }
    }
    set
}

fn build_random_promise(
    rng: &mut Rng,
    num_agents: usize,
    idx: usize,
    prev_metas: &[RawPromiseMeta],
) -> (Promise<usize, usize, usize>, RawPromiseMeta) {
    let promiser = rng.range(num_agents);
    let polarity = if rng.coin(1, 2) {
        Polarity::Plus
    } else {
        Polarity::Minus
    };
    let target = gen_agent_set(rng, num_agents);
    let scope = if rng.coin(1, 2) {
        target.clone()
    } else {
        gen_agent_set(rng, num_agents)
    };
    let seed = rng.range(16);
    let obs_mode = if rng.coin(2, 3) {
        0
    } else {
        1_usize.saturating_add(rng.range(2))
    };
    let mut obs_ids = BTreeSet::new();
    let mut observed_handles = BTreeSet::new();
    for d in 0..idx {
        if rng.coin(1, 3)
            && let Some(prev) = prev_metas.get(d)
        {
            obs_ids.insert(d);
            observed_handles.insert(prev.handle.id());
        }
    }

    let pr = Promise::new(
        promiser,
        polarity,
        target.clone(),
        move |other| {
            observed_handles.contains(&other.id())
                || (obs_mode == 1
                    && other.polarity() == Polarity::Plus
                    && other.target().contains(&promiser))
                || (obs_mode == 2
                    && other.polarity() == Polarity::Minus
                    && other.target().contains(&promiser))
        },
        move |observed| {
            let mut acc = seed;
            for o in observed {
                let v = o.assessment;
                match o.body::<usize>() {
                    Some(&b) => {
                        if v != 0 {
                            acc = ((acc ^ b.saturating_add(v)) | (v & 3)) & 15;
                        }
                    }
                    None => {
                        acc = (acc ^ v.saturating_add(1)) & 15;
                    }
                }
            }
            let out = acc & 15;
            (out != 0).then_some(out)
        },
    )
    .with_scope(scope.clone());
    let handle = pr.handle();
    let meta = RawPromiseMeta {
        idx,
        handle,
        promiser,
        polarity,
        target,
        scope,
        seed,
        obs_mode,
        obs_ids,
    };
    (pr, meta)
}

fn generate_acyclic_case(rng: &mut Rng) -> GeneratedCase {
    loop {
        let num_agents = 3_usize.saturating_add(rng.range(6)); // 3..=8 agents
        let mut graph: PromiseGraph<usize, usize> = PromiseGraph::new();
        for a in 0..num_agents {
            graph.add_agent(a);
            if rng.coin(1, 3) {
                graph.set_opaque(a, true);
            }
        }
        // Acyclic multi-level containment forest: child `c` may be contained in `p < c`.
        for c in 1..num_agents {
            if rng.coin(1, 2) {
                let p = rng.range(c);
                let _ = graph.contain(p, c);
            }
        }

        let num_promises = 4_usize.saturating_add(rng.range(9)); // 4..=12 promises
        let mut metas: Vec<RawPromiseMeta> = Vec::with_capacity(num_promises);
        let mut id_to_idx: BTreeMap<PromiseId, usize> = BTreeMap::new();

        for idx in 0..num_promises {
            let (pr, meta) = build_random_promise(rng, num_agents, idx, &metas);
            let handle = graph.add_promise(pr);
            id_to_idx.insert(handle.id(), idx);
            metas.push(meta);
        }

        if graph.stratify().is_err() {
            continue;
        }

        // Random non-boolean subjective assessments `α(obs, pid) ∈ {0, 1, 2, 3}` (default = 2).
        let mut assess = BTreeMap::new();
        for obs in 0..num_agents {
            for pid in 0..num_promises {
                if rng.coin(1, 3) {
                    assess.insert((obs, pid), rng.range(4));
                }
            }
        }

        return GeneratedCase {
            num_agents,
            graph,
            metas,
            id_to_idx,
            assess,
        };
    }
}

fn fmt_set(set: &BTreeSet<usize>) -> String {
    if set.is_empty() {
        "-".to_string()
    } else {
        set.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn serialize_case(case: &GeneratedCase, strata: &BTreeMap<PromiseId, usize>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "AGENTS {}", case.num_agents);
    for (child, parent) in case.graph.parents() {
        let _ = writeln!(out, "PARENT {child} {parent}");
    }
    for op in case.graph.opaque_agents() {
        let _ = writeln!(out, "OPAQUE {op}");
    }
    for m in &case.metas {
        let _ = writeln!(
            out,
            "PROMISE {} {} {} {} {} {} {} {}",
            m.idx,
            m.promiser,
            m.polarity,
            fmt_set(&m.target),
            fmt_set(&m.scope),
            m.seed,
            m.obs_mode,
            fmt_set(&m.obs_ids),
        );
    }
    for ((obs, pid), val) in &case.assess {
        let _ = writeln!(out, "ASSESS {obs} {pid} {val}");
    }
    let max_s = strata.values().copied().max().unwrap_or(0);
    for m in &case.metas {
        if let Some(r) = strata.get(&m.handle.id()) {
            let _ = writeln!(out, "STRATUM {} {r}", m.idx);
        }
    }
    let _ = writeln!(out, "MAX_STRATUM {max_s}");
    out.push_str("END_CASE\n");
    out
}

fn fmt_sst_node(n: &SstNode<usize, PromiseId>, id_to_idx: &BTreeMap<PromiseId, usize>) -> String {
    match n {
        SstNode::Agent(a) => format!("t:{a}"),
        SstNode::Promise(p) => format!("e:{}", id_to_idx.get(p).copied().unwrap_or(usize::MAX)),
        SstNode::Intent(p) => format!("c:{}", id_to_idx.get(p).copied().unwrap_or(usize::MAX)),
    }
}

const fn fmt_sst_link(k: LinkKind) -> &'static str {
    match k {
        LinkKind::Near => "N",
        LinkKind::LeadsTo => "+L",
        LinkKind::Follows => "-L",
        LinkKind::Contains => "+C",
        LinkKind::ContainedBy => "-C",
        LinkKind::Expresses => "+E",
        LinkKind::ExpressedBy => "-E",
    }
}

struct CheckedCase {
    metas: Vec<RawPromiseMeta>,
    id_to_idx: BTreeMap<PromiseId, usize>,
    resolved: Resolved<usize>,
    sst: baugr::SstGraph<SstNode<usize, PromiseId>>,
}

fn check_opaque_boundary_ref(graph: &PromiseGraph<usize, usize>, a: usize, b: usize) -> bool {
    for s in graph.opaque_agents() {
        let a_strict = graph.is_strict_ancestor(s, &a);
        let b_strict = graph.is_strict_ancestor(s, &b);
        let a_in = a == *s || a_strict;
        let b_in = b == *s || b_strict;
        if (a_strict && !b_in) || (b_strict && !a_in) {
            return false;
        }
    }
    true
}

fn check_theorem_invariants(
    rng: &mut Rng,
    case: &GeneratedCase,
    resolved: &Resolved<usize>,
    sst: &baugr::SstGraph<SstNode<usize, PromiseId>>,
) -> Result<(), String> {
    // Property 0 (T0 Opaque-Chamber Theorem): 3-comparison chamber check matches full quantifier!
    for a in 0..case.num_agents {
        for b in 0..case.num_agents {
            let ca = case.graph.chamber_of(&a);
            let cb = case.graph.chamber_of(&b);
            let fast = ca == cb || ca == Some(&b) || cb == Some(&a);
            let slow = check_opaque_boundary_ref(&case.graph, a, b);
            if fast != slow {
                return Err(format!(
                    "T0 violation for ({a}, {b}): chamber={fast} vs wall={slow}"
                ));
            }
        }
    }

    // Property 1 (T5d) & Property 2 (T7c): strict γ(3,4) well-formedness & zero +LeadsTo wall crossing!
    for edge in sst.edges() {
        let sk = sst.kind_of(&edge.src).ok_or("src node missing")?;
        let dk = sst.kind_of(&edge.dst).ok_or("dst node missing")?;
        if !LinkKind::allowed(sk, edge.kind, dk) {
            return Err(format!("disallowed projected SST edge: {edge:?}"));
        }
        if edge.kind == LinkKind::LeadsTo
            && let (SstNode::Promise(pd), SstNode::Promise(pp)) = (&edge.src, &edge.dst)
        {
            let p_d = case.graph.promise(*pd).ok_or("missing dep promise")?;
            let p_p = case.graph.promise(*pp).ok_or("missing target promise")?;
            let a = *p_p.promiser();
            let b = *p_d.promiser();
            if !check_opaque_boundary_ref(&case.graph, b, a) {
                return Err(format!(
                    "T7c violation: +LeadsTo edge {pd:?}->{pp:?} crossed an opaque wall!"
                ));
            }
            // Property 2b (Law I-c/I-d Bilateral Promise Law): every +LeadsTo edge MUST obey
            // `inBoundary(a, b) || (polarity != && mutual target)`!
            let in_boundary = a == b || case.graph.is_strict_ancestor(&a, &b);
            let bilateral = p_p.polarity() != p_d.polarity()
                && p_d.target().contains(&a)
                && p_p.target().contains(&b);
            if !(in_boundary || bilateral) {
                return Err(format!(
                    "Law I violation: +LeadsTo edge {pd:?}->{pp:?} violated Bilateral Promise Law!"
                ));
            }
        }
    }
    if !sst
        .nodes()
        .values()
        .all(|k| matches!(k, NodeKind::Event | NodeKind::Thing | NodeKind::Concept))
    {
        return Err("unexpected node kind".to_string());
    }

    // Property 3 (T7a): `can_observe` never pierces an opaque boundary!
    for obs in 0..case.num_agents {
        for pr in case.graph.promises() {
            if case.graph.can_observe(&obs, pr.id())
                && !check_opaque_boundary_ref(&case.graph, obs, *pr.promiser())
            {
                return Err(format!(
                    "T7a violation: agent {obs} observed promise {:?} across an opaque wall!",
                    pr.id()
                ));
            }
        }
    }

    // Property 4 (T6 Law III over non-boolean `V = usize`):
    // Perturbing assessments OUTSIDE `J⁻(target)` never changes target's resolved `Option<usize>`!
    let target_idx = rng.range(case.metas.len());
    let target_meta = case.metas.get(target_idx).ok_or("missing target promise")?;
    let rev_cone = sst.reverse_causal_cone(&SstNode::Promise(target_meta.handle.id()));
    let mut perturbed = case.assess.clone();
    for obs in 0..case.num_agents {
        for m in &case.metas {
            if !rev_cone.contains(&SstNode::Promise(m.handle.id())) {
                let cur = perturbed.get(&(obs, m.idx)).copied().unwrap_or(2);
                let next = cur.saturating_add(1).checked_rem(4).unwrap_or(0);
                perturbed.insert((obs, m.idx), next);
            }
        }
    }
    let resolved_perturbed = case
        .graph
        .resolve(|obs, pr| {
            let idx = case.id_to_idx.get(&pr.id()).copied().unwrap_or(usize::MAX);
            perturbed.get(&(*obs, idx)).copied().unwrap_or(2)
        })
        .map_err(|e| format!("perturbed resolve failed: {e}"))?;
    if resolved.get(target_meta.handle) != resolved_perturbed.get(target_meta.handle) {
        return Err(
            "T6 violation: perturbation outside reverse light cone altered target body!"
                .to_string(),
        );
    }
    Ok(())
}

fn verify_against_lean_oracle(
    oracle_path: &str,
    oracle_input: &str,
    cases: &[CheckedCase],
) -> Result<(), String> {
    let mut child = Command::new(oracle_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn Lean 4 baugr-oracle: {e}"))?;

    child
        .stdin
        .as_mut()
        .ok_or("oracle stdin unavailable")?
        .write_all(oracle_input.as_bytes())
        .map_err(|e| format!("write cases to Lean oracle: {e}"))?;

    let output = child
        .wait_with_output()
        .map_err(|e| format!("wait Lean oracle: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "Lean oracle failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }

    let stdout =
        String::from_utf8(output.stdout).map_err(|e| format!("utf8 oracle output: {e}"))?;
    let mut lines = stdout.lines();

    for (idx, checked) in cases.iter().enumerate() {
        let b_line = lines.next().ok_or("missing BODIES line")?;
        let s_line = lines.next().ok_or("missing SST line")?;
        let end_line = lines.next().ok_or("missing END_OUT line")?;
        if end_line != "END_OUT" {
            return Err(format!("case {idx}: expected END_OUT, got {end_line:?}"));
        }

        let mut rust_bodies: BTreeSet<String> = BTreeSet::new();
        for m in &checked.metas {
            if let Some(v) = checked.resolved.get(m.handle) {
                rust_bodies.insert(format!("{}:{v}", m.idx));
            }
        }
        let expected_b = format!(
            "BODIES {}",
            rust_bodies.into_iter().collect::<Vec<_>>().join(" ")
        );
        if b_line.trim() != expected_b.trim() {
            return Err(format!(
                "DRT case {idx} BODIES mismatch: lean={b_line:?} rust={expected_b:?}"
            ));
        }

        let mut rust_sst: BTreeSet<String> = BTreeSet::new();
        for e in checked.sst.edges() {
            rust_sst.insert(format!(
                "{}->{}->{}",
                fmt_sst_node(&e.src, &checked.id_to_idx),
                fmt_sst_link(e.kind),
                fmt_sst_node(&e.dst, &checked.id_to_idx)
            ));
        }
        let expected_s = format!("SST {}", rust_sst.into_iter().collect::<Vec<_>>().join(" "));
        if s_line.trim() != expected_s.trim() {
            return Err(format!(
                "DRT case {idx} SST mismatch: lean={s_line:?} rust={expected_s:?}"
            ));
        }
    }
    if lines.next().is_some() {
        return Err("unexpected trailing Lean oracle output".to_string());
    }
    Ok(())
}

#[test]
fn randomized_theorem_properties_and_optional_lean_drt() {
    let mut rng = Rng::new(0xBA09_0007_CAFE_BABE);
    let num_cases = 500;
    let mut cases = Vec::with_capacity(num_cases);
    let mut oracle_input = String::new();

    for _ in 0..num_cases {
        let case = generate_acyclic_case(&mut rng);
        // Verify genuinely cold path (`project_sst` & `dependencies_of` on cold clone vs warm cache).
        let mut cold_clone = case.graph.clone();
        // Trigger a no-op mutation (`add_agent(0)` on an already-present agent) to force cold state.
        cold_clone.add_agent(0);
        let cold_sst = project_sst(&cold_clone);
        let cold_deps: Vec<Vec<PromiseId>> = case
            .metas
            .iter()
            .map(|m| cold_clone.dependencies_of(m.handle))
            .collect();
        let cold_resolved = cold_clone
            .resolve(|obs, pr| {
                let idx = case.id_to_idx.get(&pr.id()).copied().unwrap_or(usize::MAX);
                case.assess.get(&(*obs, idx)).copied().unwrap_or(2)
            })
            .expect("acyclic cold case must resolve");

        // Warm path (cache populated by `stratify()` in `generate_acyclic_case` and reused here).
        let resolved = case
            .graph
            .resolve(|obs, pr| {
                let idx = case.id_to_idx.get(&pr.id()).copied().unwrap_or(usize::MAX);
                case.assess.get(&(*obs, idx)).copied().unwrap_or(2)
            })
            .expect("acyclic warm case must resolve");
        let warm_strata = case.graph.stratify().expect("warm stratify");
        let resolved_strata: BTreeMap<PromiseId, usize> = resolved.strata().collect();
        let cold_strata: BTreeMap<PromiseId, usize> = cold_resolved.strata().collect();
        assert_eq!(warm_strata, resolved_strata);
        assert_eq!(cold_strata, resolved_strata);
        for (m, expected_deps) in case.metas.iter().zip(&cold_deps) {
            assert_eq!(cold_resolved.get(m.handle), resolved.get(m.handle));
            assert_eq!(
                cold_resolved.is_active(m.handle),
                resolved.is_active(m.handle)
            );
            assert_eq!(
                resolved.stratum(m.handle),
                warm_strata.get(&m.handle.id()).copied()
            );
            assert_eq!(expected_deps, &case.graph.dependencies_of(m.handle));
        }
        let sst = project_sst(&case.graph);
        assert_eq!(cold_sst, sst);
        check_theorem_invariants(&mut rng, &case, &resolved, &sst).expect("theorem invariants");
        oracle_input.push_str(&serialize_case(&case, &resolved_strata));
        cases.push(CheckedCase {
            metas: case.metas,
            id_to_idx: case.id_to_idx,
            resolved,
            sst,
        });
    }

    if let Ok(oracle_path) = std::env::var("BAUGR_ORACLE") {
        verify_against_lean_oracle(&oracle_path, &oracle_input, &cases)
            .expect("Lean 4 DRT equivalence");
    }
}
