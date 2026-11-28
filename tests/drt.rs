//! Cedar VGD Differential Randomized Testing (Rust `baugr` ↔ Lean 4 `baugr-oracle`)
//! plus standalone randomized property verification of all formal theorems (T0–T7).
//!
//! - Runs 500 randomized acyclic `PromiseGraph` cases with:
//!   - `Polarity::{Plus, Minus}`, explicit `BTreeSet` `target` & `scope`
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

use baugr::{LinkKind, NodeKind, Polarity, Promise, PromiseGraph, Resolved, SstNode, project_sst};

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

/// Deterministic DRT promise mirroring `Baugr.Oracle.Main` 1:1.
/// Note: `idx` is placed first purely so `Ord` matches the Lean oracle's promise list order
/// for deterministic non-commutative fold verification.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct DrtPromise {
    idx: usize,
    promiser: usize,
    polarity: Polarity,
    target: BTreeSet<usize>,
    scope: BTreeSet<usize>,
    seed: usize,
    obs_mode: usize, // 0 = explicit ids only, 1 = + Plus targeting promiser, 2 = + Minus targeting promiser
    obs_ids: BTreeSet<usize>,
}

impl Promise for DrtPromise {
    type Agent = usize;
    type Body = usize;
    /// Non-boolean subjective assessment value (`0..=3`).
    type Assessment = usize;

    fn promiser(&self) -> &usize {
        &self.promiser
    }

    fn polarity(&self) -> Polarity {
        self.polarity
    }

    fn target(&self) -> &BTreeSet<usize> {
        &self.target
    }

    fn scope(&self) -> &BTreeSet<usize> {
        &self.scope
    }

    fn observes(&self, other: &Self) -> bool {
        self.obs_ids.contains(&other.idx)
            || (self.obs_mode == 1
                && other.polarity == Polarity::Plus
                && other.target.contains(&self.promiser))
            || (self.obs_mode == 2
                && other.polarity == Polarity::Minus
                && other.target.contains(&self.promiser))
    }

    fn eval(&self, observed: &[(&Self, Option<&usize>, usize)]) -> Option<usize> {
        let mut acc = self.seed;
        for &(_, body_opt, v) in observed {
            match body_opt {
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
    }
}

struct GeneratedCase {
    num_agents: usize,
    graph: PromiseGraph<DrtPromise>,
    promises_by_idx: Vec<DrtPromise>,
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

fn generate_acyclic_case(rng: &mut Rng) -> GeneratedCase {
    loop {
        let num_agents = 3_usize.saturating_add(rng.range(6)); // 3..=8 agents
        let mut graph = PromiseGraph::new();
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
        let mut promises_by_idx = Vec::with_capacity(num_promises);
        for idx in 0..num_promises {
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
            // Bias toward lower indices so acyclic graphs generate rapidly while still allowing mode 1/2
            // to create realistic cross-index dependencies and occasional cycles (filtered below).
            for d in 0..idx {
                if rng.coin(1, 3) {
                    obs_ids.insert(d);
                }
            }
            let pr = DrtPromise {
                idx,
                promiser,
                polarity,
                target,
                scope,
                seed,
                obs_mode,
                obs_ids,
            };
            graph.add_promise(pr.clone());
            promises_by_idx.push(pr);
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
            promises_by_idx,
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

fn serialize_case(case: &GeneratedCase, strata: &BTreeMap<DrtPromise, usize>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "AGENTS {}", case.num_agents);
    for (child, parent) in case.graph.parents() {
        let _ = writeln!(out, "PARENT {child} {parent}");
    }
    for op in case.graph.opaque_agents() {
        let _ = writeln!(out, "OPAQUE {op}");
    }
    for pr in case.graph.promises() {
        let _ = writeln!(
            out,
            "PROMISE {} {} {} {} {} {} {} {}",
            pr.idx,
            pr.promiser,
            pr.polarity,
            fmt_set(&pr.target),
            fmt_set(&pr.scope),
            pr.seed,
            pr.obs_mode,
            fmt_set(&pr.obs_ids),
        );
    }
    for ((obs, pid), val) in &case.assess {
        let _ = writeln!(out, "ASSESS {obs} {pid} {val}");
    }
    let max_s = strata.values().copied().max().unwrap_or(0);
    for (pr, r) in strata {
        let _ = writeln!(out, "STRATUM {} {r}", pr.idx);
    }
    let _ = writeln!(out, "MAX_STRATUM {max_s}");
    out.push_str("END_CASE\n");
    out
}

fn fmt_sst_node(n: &SstNode<usize, DrtPromise>) -> String {
    match n {
        SstNode::Agent(a) => format!("t:{a}"),
        SstNode::Promise(p) => format!("e:{}", p.idx),
        SstNode::Intent(p) => format!("c:{}", p.idx),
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
    resolved: Resolved<DrtPromise>,
    sst: baugr::SstGraph<SstNode<usize, DrtPromise>>,
}

fn check_opaque_boundary_ref(graph: &PromiseGraph<DrtPromise>, a: usize, b: usize) -> bool {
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
    resolved: &Resolved<DrtPromise>,
    sst: &baugr::SstGraph<SstNode<usize, DrtPromise>>,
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
            && !check_opaque_boundary_ref(&case.graph, pd.promiser, pp.promiser)
        {
            return Err(format!(
                "T7c violation: +LeadsTo edge {}->{} crossed an opaque wall!",
                pd.idx, pp.idx
            ));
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
            if case.graph.can_observe(&obs, pr)
                && !check_opaque_boundary_ref(&case.graph, obs, pr.promiser)
            {
                return Err(format!(
                    "T7a violation: agent {obs} observed promise {} across an opaque wall!",
                    pr.idx
                ));
            }
        }
    }

    // Property 4 (T6 Law III over non-boolean `V = usize`):
    // Perturbing assessments OUTSIDE `J⁻(target)` never changes target's resolved `Option<usize>`!
    let target_idx = rng.range(case.promises_by_idx.len());
    let target_pr = case
        .promises_by_idx
        .get(target_idx)
        .ok_or("missing target promise")?;
    let rev_cone = sst.reverse_causal_cone(&SstNode::Promise(target_pr.clone()));
    let mut perturbed = case.assess.clone();
    for obs in 0..case.num_agents {
        for pr in &case.promises_by_idx {
            if !rev_cone.contains(&SstNode::Promise(pr.clone())) {
                let cur = perturbed.get(&(obs, pr.idx)).copied().unwrap_or(2);
                let next = cur.saturating_add(1).checked_rem(4).unwrap_or(0);
                perturbed.insert((obs, pr.idx), next);
            }
        }
    }
    let resolved_perturbed = case
        .graph
        .resolve(|obs, pr| perturbed.get(&(*obs, pr.idx)).copied().unwrap_or(2))
        .map_err(|e| format!("perturbed resolve failed: {e}"))?;
    if resolved.get(target_pr) != resolved_perturbed.get(target_pr) {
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
        for (pr, body_opt) in &checked.resolved.bodies {
            if let Some(v) = body_opt {
                rust_bodies.insert(format!("{}:{v}", pr.idx));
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
                fmt_sst_node(&e.src),
                fmt_sst_link(e.kind),
                fmt_sst_node(&e.dst)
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
    let mut rng = Rng::new(0xBA09_0006_CAFE_BABE);
    let num_cases = 500;
    let mut cases = Vec::with_capacity(num_cases);
    let mut oracle_input = String::new();

    for _ in 0..num_cases {
        let case = generate_acyclic_case(&mut rng);
        let resolved = case
            .graph
            .resolve(|obs, pr| case.assess.get(&(*obs, pr.idx)).copied().unwrap_or(2))
            .expect("acyclic case must resolve");
        let sst = project_sst(&case.graph);
        check_theorem_invariants(&mut rng, &case, &resolved, &sst).expect("theorem invariants");
        oracle_input.push_str(&serialize_case(&case, &resolved.strata));
        cases.push(CheckedCase { resolved, sst });
    }

    if let Ok(oracle_path) = std::env::var("BAUGR_ORACLE") {
        verify_against_lean_oracle(&oracle_path, &oracle_input, &cases)
            .expect("Lean 4 DRT equivalence");
    }
}
