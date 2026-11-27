//! Cedar VGD Differential Randomized Testing (Rust `baugr` ↔ Lean 4 `baugr-oracle`)
//! plus standalone randomized property verification of all formal theorems (T0–T7).
//!
//! - Always runs 500 randomized property checks covering all 3 `Spec` variants (`Fixed`,
//!   `Conditional`, `Derived`), unified 2-atom `Obs` (`Promise`, `Bindings`), flat counting
//!   `Cond` (`Count` including multi-channel sums and trivial `k=0`/`k>max` bounds,
//!   `AtLeast`, nested `Not`), `Scope::Default` + `Scope::Explicit`, randomized
//!   `may_overlap` channel masks, nested opaque chambers, and observer-local broken `α`:
//!   - **T0**: O(1) Opaque-Chamber equivalence vs. full wall quantifier
//!   - **T5d**: strict γ(3,4) well-formedness
//!   - **T7a/T7c**: opaque non-piercing & zero direct `+LeadsTo` causal crossing
//!   - **T6**: tight reverse light-cone containment over resolved value bodies
//! - When `BAUGR_ORACLE` points to the compiled Lean 4 `baugr-oracle` executable (wired
//!   automatically by `nix flake check` and `just drt`), also verifies bit-for-bit
//!   equivalence of resolved bodies, bindings + overlaps, and SST edges across all 500 cases.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

use baugr::{
    AgentSet, Body, BodyAlgebra, Cond, DeriveAlgebra, LinkKind, LocalView, NodeKind, Obs, Promise,
    PromiseSystem, Resolved, Scope, Spec, SpecRef, SstNode, project_sst,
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

/// Exact bitmask mutual-information `BodyAlgebra` + `DeriveAlgebra` matching
/// `Baugr.Oracle.Main.bitmaskAlgebra`, `ruleCompat`, and `deriveBitmask`.
#[derive(Clone, Copy, Debug)]
struct BitmaskAlgebra;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BitmaskRule {
    seed: usize,
    chan_mask: usize,
}

impl BodyAlgebra for BitmaskAlgebra {
    type Offer = usize;
    type Use = usize;
    type Overlap = usize;

    fn overlap(&self, o: &usize, u: &usize) -> Option<usize> {
        let m = o & u;
        (m != 0).then_some(m)
    }
}

fn eval_bitmask_rule(
    seed: usize,
    obs: &LocalView<'_, usize, usize, BitmaskAlgebra>,
) -> Option<usize> {
    let body_val = |b: &Body<usize, usize>| match *b {
        Body::Offer(v) | Body::Use(v) => v,
    };
    let mut acc = seed;
    for (_, _, b) in obs.promises() {
        acc |= body_val(b);
    }
    for e in obs.bindings() {
        acc = (acc ^ body_val(e.partner_body)) | e.overlap;
    }
    let out = acc & 7;
    (out != 0).then_some(out)
}

impl DeriveAlgebra<usize, usize, BitmaskRule> for BitmaskAlgebra {
    fn may_overlap(
        &self,
        offer: SpecRef<'_, usize, BitmaskRule>,
        use_: SpecRef<'_, usize, BitmaskRule>,
    ) -> bool {
        let om = match offer {
            SpecRef::Fixed(v) => *v,
            SpecRef::Derived(r) => r.chan_mask,
        };
        let um = match use_ {
            SpecRef::Fixed(v) => *v,
            SpecRef::Derived(r) => r.chan_mask,
        };
        (om & um) != 0
    }

    fn derive_offer(
        &self,
        rule: &BitmaskRule,
        obs: &LocalView<'_, usize, usize, Self>,
    ) -> Option<usize> {
        eval_bitmask_rule(rule.seed, obs)
    }

    fn derive_use(
        &self,
        rule: &BitmaskRule,
        obs: &LocalView<'_, usize, usize, Self>,
    ) -> Option<usize> {
        eval_bitmask_rule(rule.seed, obs)
    }
}

struct GeneratedCase {
    num_agents: usize,
    sys: PromiseSystem<usize, usize, BitmaskAlgebra, BitmaskRule>,
    broken: BTreeSet<(usize, usize)>,
}

fn gen_agent_set(rng: &mut Rng, num_agents: usize) -> AgentSet<usize> {
    if rng.coin(1, 3) {
        AgentSet::All
    } else {
        let mut set = BTreeSet::new();
        for a in 0..num_agents {
            if rng.coin(1, 2) {
                set.insert(a);
            }
        }
        AgentSet::Set(set)
    }
}

fn gen_one_obs(
    rng: &mut Rng,
    promiser: usize,
    max_id: usize,
    sys: &PromiseSystem<usize, usize, BitmaskAlgebra, BitmaskRule>,
) -> Obs<usize> {
    match rng.range(3) {
        0 => {
            // Prefer boundary promises (own or interior) so opaque walls & emergence are well-exercised.
            let boundary_pids: Vec<usize> = sys
                .promises()
                .values()
                .filter(|pr| {
                    pr.id < max_id
                        && (pr.promiser == promiser
                            || sys.is_strict_ancestor(&promiser, &pr.promiser))
                })
                .map(|pr| pr.id)
                .collect();
            let q = boundary_pids
                .get(rng.range(boundary_pids.len()))
                .copied()
                .unwrap_or_else(|| rng.range(max_id));
            Obs::promise(q)
        }
        1 => Obs::promise(rng.range(max_id)),
        _ => Obs::bindings(rng.range(max_id)),
    }
}

fn gen_obs_list(
    rng: &mut Rng,
    promiser: usize,
    max_dep_id: usize,
    sys: &PromiseSystem<usize, usize, BitmaskAlgebra, BitmaskRule>,
) -> Vec<Obs<usize>> {
    if max_dep_id == 0 {
        return Vec::new();
    }
    let count = 1_usize.saturating_add(rng.range(3)); // 1..=3 observations (may include duplicates!)
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(gen_one_obs(rng, promiser, max_dep_id, sys));
    }
    out
}

fn gen_cond(
    rng: &mut Rng,
    promiser: usize,
    num_promises: usize,
    sys: &PromiseSystem<usize, usize, BitmaskAlgebra, BitmaskRule>,
    depth: usize,
    allow_neg: bool,
) -> Cond<usize> {
    if depth == 0 || num_promises == 0 || rng.coin(1, 5) {
        return if rng.coin(4, 5) {
            Cond::always()
        } else {
            Cond::never()
        };
    }
    let choice = rng.range(if allow_neg { 4 } else { 3 });
    match choice {
        0 => {
            // Single or multi-channel `Cond::count` (including `k = 0` and `k > max` edge cases!)
            let n = 1_usize.saturating_add(rng.range(3));
            let k = rng.range(n.saturating_add(2));
            let mut os = Vec::with_capacity(n);
            for _ in 0..n {
                os.push(gen_one_obs(rng, promiser, num_promises, sys));
            }
            Cond::count(k, os)
        }
        1 => {
            // Single `Obs::promise` or `Obs::bindings`
            if rng.coin(1, 2) {
                Cond::promise(
                    gen_one_obs(rng, promiser, num_promises, sys)
                        .target_id()
                        .to_owned(),
                )
            } else {
                Cond::bound_at_least(rng.range(num_promises), rng.range(3))
            }
        }
        2 => {
            let n = 1_usize.saturating_add(rng.range(3));
            let k = rng.range(n.saturating_add(2)); // includes `k = 0` and `k > n`!
            let mut cs = Vec::with_capacity(n);
            for _ in 0..n {
                cs.push(gen_cond(
                    rng,
                    promiser,
                    num_promises,
                    sys,
                    depth.saturating_sub(1),
                    allow_neg,
                ));
            }
            Cond::at_least(k, cs)
        }
        _ => !gen_cond(
            rng,
            promiser,
            num_promises,
            sys,
            depth.saturating_sub(1),
            allow_neg,
        ),
    }
}

fn generate_stratifiable_case(rng: &mut Rng) -> GeneratedCase {
    loop {
        let num_agents = 3_usize.saturating_add(rng.range(5)); // 3..=7 agents
        let mut sys = PromiseSystem::with_rules(BitmaskAlgebra);
        for a in 0..num_agents {
            let opaque = rng.coin(1, 3);
            sys.add_superagent(a, opaque);
        }
        // Acyclic multi-level parent hierarchy: child `c` may have parent `p < c`.
        for c in 1..num_agents {
            if rng.coin(1, 2) {
                let p = rng.range(c);
                let _ = sys.contain(p, c);
            }
        }
        let num_promises = 4_usize.saturating_add(rng.range(8)); // 4..=11 promises
        // Pass 1: create mix of `Fixed` and `Derived` promises with `Scope::Default` & `Scope::Explicit`.
        for pid in 0..num_promises {
            let promiser = rng.range(num_agents);
            let target = gen_agent_set(rng, num_agents);
            let use_default_scope = rng.coin(1, 2);
            let explicit_scope = gen_agent_set(rng, num_agents);
            let is_offer = rng.coin(1, 2);
            let is_derived = pid > 0 && rng.coin(1, 3);
            let mut pr = if is_derived {
                let obs = gen_obs_list(rng, promiser, pid, &sys);
                let rule = BitmaskRule {
                    seed: rng.range(8),
                    chan_mask: 1_usize.saturating_add(rng.range(7)),
                };
                if is_offer {
                    Promise::derive_offer(pid, promiser, target, obs, rule)
                } else {
                    Promise::derive_use(pid, promiser, target, obs, rule)
                }
            } else {
                let body_bits = 1_usize.saturating_add(rng.range(7));
                if is_offer {
                    Promise::offer(pid, promiser, target, body_bits)
                } else {
                    Promise::accept(pid, promiser, target, body_bits)
                }
            };
            if !use_default_scope {
                pr = pr.with_scope(explicit_scope);
            }
            sys.add_promise(pr);
        }
        // Pass 2: upgrade a subset of `Fixed` promises to `Conditional` (with positive cycles,
        // multi-channel counts, trivial `k=0`/`k>max` bounds, and nested negations!).
        let mut updated = Vec::with_capacity(num_promises);
        for pid in 0..num_promises {
            if let Some(mut pr) = sys.promises().get(&pid).cloned()
                && pr.is_fixed()
                && rng.coin(2, 3)
            {
                let allow_neg = rng.coin(1, 3);
                let cond = gen_cond(rng, pr.promiser, num_promises, &sys, 2, allow_neg);
                pr.body = match pr.body {
                    Body::Offer(Spec::Fixed(v)) => {
                        Body::Offer(Spec::Conditional { value: v, cond })
                    }
                    Body::Use(Spec::Fixed(v)) => Body::Use(Spec::Conditional { value: v, cond }),
                    other => other,
                };
                updated.push(pr);
            }
        }
        for pr in updated {
            sys.add_promise(pr);
        }

        if sys.stratify().is_err() {
            continue;
        }

        // Random observer-local broken assessments α_obs(pid) = false.
        let mut broken = BTreeSet::new();
        for obs in 0..num_agents {
            for pid in 0..num_promises {
                if rng.coin(1, 6) {
                    broken.insert((obs, pid));
                }
            }
        }

        return GeneratedCase {
            num_agents,
            sys,
            broken,
        };
    }
}

fn fmt_agent_set(set: &AgentSet<usize>) -> String {
    match set {
        AgentSet::All => "*".to_string(),
        AgentSet::Set(s) if s.is_empty() => "-".to_string(),
        AgentSet::Set(s) => s
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(","),
    }
}

fn fmt_scope(scope: &Scope<usize>) -> String {
    match scope {
        Scope::Default => "D".to_string(),
        Scope::Explicit(set) => fmt_agent_set(set),
    }
}

fn fmt_obs_slice(obs: &[Obs<usize>]) -> String {
    obs.iter()
        .map(|o| match o {
            Obs::Promise(q) => format!("P {q}"),
            Obs::Bindings(q) => format!("B {q}"),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn fmt_cond(c: &Cond<usize>) -> String {
    match c {
        Cond::Count(k, os) => {
            if os.is_empty() {
                format!("M {k} 0")
            } else {
                format!("M {k} {} {}", os.len(), fmt_obs_slice(os))
            }
        }
        Cond::AtLeast(0, cs) if cs.is_empty() => "T".to_string(),
        Cond::AtLeast(1, cs) if cs.is_empty() => "F".to_string(),
        Cond::AtLeast(k, cs) => {
            let mut s = format!("K {k} {}", cs.len());
            for sub in cs {
                s.push(' ');
                s.push_str(&fmt_cond(sub));
            }
            s
        }
        Cond::Not(inner) => format!("N {}", fmt_cond(inner)),
    }
}

fn serialize_case(case: &GeneratedCase, strata: &BTreeMap<usize, usize>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "AGENTS {}", case.num_agents);
    for (child, parent) in case.sys.parents() {
        let _ = writeln!(out, "PARENT {child} {parent}");
    }
    for op in case.sys.opaque_superagents() {
        let _ = writeln!(out, "OPAQUE {op}");
    }
    for pr in case.sys.promises().values() {
        let pol = if pr.is_offer() { "O" } else { "U" };
        let tgt = fmt_agent_set(&pr.target);
        let sc = fmt_scope(&pr.scope);
        match &pr.body {
            Body::Offer(Spec::Fixed(v)) | Body::Use(Spec::Fixed(v)) => {
                let _ = writeln!(out, "FIXED {} {} {pol} {tgt} {sc} {v}", pr.id, pr.promiser);
            }
            Body::Offer(Spec::Conditional { value: v, cond })
            | Body::Use(Spec::Conditional { value: v, cond }) => {
                let _ = writeln!(
                    out,
                    "COND {} {} {pol} {tgt} {sc} {v} {}",
                    pr.id,
                    pr.promiser,
                    fmt_cond(cond)
                );
            }
            Body::Offer(Spec::Derived { obs, rule }) | Body::Use(Spec::Derived { obs, rule }) => {
                let obs_vec: Vec<Obs<usize>> = obs.iter().copied().collect();
                let obs_str = fmt_obs_slice(&obs_vec);
                let _ = writeln!(
                    out,
                    "DERIVED {} {} {pol} {tgt} {sc} {} {} {} {obs_str}",
                    pr.id,
                    pr.promiser,
                    rule.seed,
                    rule.chan_mask,
                    obs_vec.len(),
                );
            }
        }
    }
    for (obs, pid) in &case.broken {
        let _ = writeln!(out, "BROKEN {obs} {pid}");
    }
    let max_s = strata.values().copied().max().unwrap_or(0);
    for (pid, r) in strata {
        let _ = writeln!(out, "STRATUM {pid} {r}");
    }
    let _ = writeln!(out, "MAX_STRATUM {max_s}");
    let _ = writeln!(out, "STEPS {}", case.sys.promises().len().saturating_add(2));
    out.push_str("END_CASE\n");
    out
}

fn fmt_sst_node(n: &SstNode<usize, usize>) -> String {
    match n {
        SstNode::Agent(a) => format!("t:{a}"),
        SstNode::Promise(p) => format!("e:{p}"),
        SstNode::Intent(p) => format!("c:{p}"),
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
    resolved: Resolved<usize, usize, BitmaskAlgebra>,
    sst: baugr::SstGraph<SstNode<usize, usize>>,
}

fn check_opaque_boundary_ref(
    sys: &PromiseSystem<usize, usize, BitmaskAlgebra, BitmaskRule>,
    a: usize,
    b: usize,
) -> bool {
    for s in sys.opaque_superagents() {
        let a_strict = sys.is_strict_ancestor(s, &a);
        let b_strict = sys.is_strict_ancestor(s, &b);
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
    resolved: &Resolved<usize, usize, BitmaskAlgebra>,
    sst: &baugr::SstGraph<SstNode<usize, usize>>,
) -> Result<(), String> {
    // Property 0 (T0 Opaque-Chamber Theorem): 3-comparison chamber check matches full quantifier!
    for a in 0..case.num_agents {
        for b in 0..case.num_agents {
            let ca = case.sys.chamber_of(&a);
            let cb = case.sys.chamber_of(&b);
            let fast = ca == cb || ca == Some(&b) || cb == Some(&a);
            let slow = check_opaque_boundary_ref(&case.sys, a, b);
            if fast != slow {
                return Err(format!(
                    "T0 violation for ({a}, {b}): chamber={fast} vs wall={slow}"
                ));
            }
        }
    }

    // Property 1 (T5d): Canonical Φ : PromiseSystem -> γ(3,4) is strictly well-formed.
    for edge in sst.edges() {
        let sk = sst.kind_of(&edge.src).ok_or("src node missing")?;
        let dk = sst.kind_of(&edge.dst).ok_or("dst node missing")?;
        if !LinkKind::allowed(sk, edge.kind, dk) {
            return Err(format!("disallowed projected SST edge: {edge:?}"));
        }
        // Property 2 (T7c Strong Law II): NO +LeadsTo edge ever crosses an opaque boundary!
        if edge.kind == LinkKind::LeadsTo
            && let (SstNode::Promise(d), SstNode::Promise(p)) = (&edge.src, &edge.dst)
            && let (Some(pd), Some(pp)) = (case.sys.promises().get(d), case.sys.promises().get(p))
            && !check_opaque_boundary_ref(&case.sys, pd.promiser, pp.promiser)
        {
            return Err(format!(
                "T7c violation: +LeadsTo edge {d}->{p} crossed an opaque wall!"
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

    // Property 3 (T7a): No active binding ever pierces an opaque superagent wall.
    for b in &resolved.bindings {
        if !check_opaque_boundary_ref(&case.sys, b.promiser, b.consumer) {
            return Err(format!("binding {b:?} pierced an opaque wall"));
        }
    }

    // Property 4 (T6 Crown Jewel over full value-carrying bodies with tight zero-phantom cones!):
    // Flipping assessments OUTSIDE J⁻(target) never changes target's resolved `Option<Body>`!
    let target_pid = rng.range(case.sys.promises().len());
    let rev_cone = sst.reverse_causal_cone(&SstNode::Promise(target_pid));
    let mut flipped_broken = case.broken.clone();
    for obs in 0..case.num_agents {
        for pid in 0..case.sys.promises().len() {
            if !rev_cone.contains(&SstNode::Promise(pid)) && !flipped_broken.remove(&(obs, pid)) {
                flipped_broken.insert((obs, pid));
            }
        }
    }
    let resolved_perturbed = case
        .sys
        .resolve(|obs, pid| !flipped_broken.contains(&(*obs, *pid)))
        .map_err(|e| format!("perturbed resolve failed: {e}"))?;
    if resolved.body(&target_pid) != resolved_perturbed.body(&target_pid) {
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
        let q_line = lines.next().ok_or("missing BODIES line")?;
        let b_line = lines.next().ok_or("missing BINDINGS line")?;
        let s_line = lines.next().ok_or("missing SST line")?;
        let end_line = lines.next().ok_or("missing END_OUT line")?;
        if end_line != "END_OUT" {
            return Err(format!("case {idx}: expected END_OUT, got {end_line:?}"));
        }

        let mut rust_bodies: BTreeSet<String> = BTreeSet::new();
        for (pid, body) in &checked.resolved.bodies {
            match *body {
                Body::Offer(v) => {
                    rust_bodies.insert(format!("{pid}:O:{v}"));
                }
                Body::Use(v) => {
                    rust_bodies.insert(format!("{pid}:U:{v}"));
                }
            }
        }
        let expected_q = format!(
            "BODIES {}",
            rust_bodies.into_iter().collect::<Vec<_>>().join(" ")
        );
        if q_line.trim() != expected_q.trim() {
            return Err(format!(
                "DRT case {idx} BODIES mismatch: lean={q_line:?} rust={expected_q:?}"
            ));
        }

        let mut rust_bindings: BTreeSet<String> = BTreeSet::new();
        for b in &checked.resolved.bindings {
            rust_bindings.insert(format!("{}:{}:{}", b.offer_id, b.use_id, b.overlap));
        }
        let expected_b = format!(
            "BINDINGS {}",
            rust_bindings.into_iter().collect::<Vec<_>>().join(" ")
        );
        if b_line.trim() != expected_b.trim() {
            return Err(format!(
                "DRT case {idx} BINDINGS mismatch: lean={b_line:?} rust={expected_b:?}"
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
    let mut rng = Rng::new(0xBA09_0005_CAFE_BABE);
    let num_cases = 500;
    let mut cases = Vec::with_capacity(num_cases);
    let mut oracle_input = String::new();

    for _ in 0..num_cases {
        let case = generate_stratifiable_case(&mut rng);
        let resolved = case
            .sys
            .resolve(|obs, pid| !case.broken.contains(&(*obs, *pid)))
            .expect("stratifiable case must resolve");
        let sst = project_sst(&case.sys);
        check_theorem_invariants(&mut rng, &case, &resolved, &sst).expect("theorem invariants");
        oracle_input.push_str(&serialize_case(&case, &resolved.strata));
        cases.push(CheckedCase { resolved, sst });
    }

    if let Ok(oracle_path) = std::env::var("BAUGR_ORACLE") {
        verify_against_lean_oracle(&oracle_path, &oracle_input, &cases)
            .expect("Lean 4 DRT equivalence");
    }
}
