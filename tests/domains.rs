//! Cross-domain integration tests & L0 purity boundary guards for `baugr` v0.8:
//! 1. Bilateral Promise Law: polarity (`+`/`-`) & mutual `target` enforcement (even when `observes = |_| true` and inside `scope`)
//! 2. Bidirectional agent protocols (`A:+net -> B:-use_net -> B:+dns -> A:-use_dns -> A:+tls`) & F1 cycle rejection
//! 3. Nested Russian-doll opaque chambers, O(1) chamber queries, blocked piercing & event-horizon cuts
//! 4. Open heterogeneous per-promise payloads + non-boolean assessments (`Health`) + passive `scope \ target` witness
//! 5. Composable subgraph `merge` preserving typed `PromiseHandle<B>` & `by_agent` queries
//! 6. Structural `lint()` diagnostics (`TargetOutsideScope`, `TargetBehindOpaqueWall`, `UnknownAgent`, `IncompleteInformation`)
//! 7. Strict γ(3,4) Semantic Spacetime invariants, dual-link cones, kind-filtered sources/sinks & `coarse_grain`
//! 8. L0 purity guard (zero domain leakage or OS I/O inside `src/`)

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use baugr::{
    ContainmentError, Diagnostic, LinkKind, NodeKind, Observations, Polarity, Promise,
    PromiseGraph, PromiseHandle, PromiseId, SstGraph, SstNode, directory_of, project_sst,
};

fn when_all<B: Clone + Send + Sync + 'static>(
    promiser: &'static str,
    polarity: Polarity,
    target: &[&'static str],
    scope: &[&'static str],
    deps: Vec<PromiseId>,
    body: B,
) -> Promise<&'static str, B, bool> {
    let dep_set: BTreeSet<PromiseId> = deps.into_iter().collect();
    let expected = dep_set.len();
    Promise::new(
        promiser,
        polarity,
        target.iter().copied(),
        move |other| dep_set.contains(&other.id()),
        move |obs: Observations<'_, _, bool>| {
            (obs.len() == expected && obs.iter().all(|o| o.assessment && o.is_active()))
                .then(|| body.clone())
        },
    )
    .with_scope(scope.iter().copied())
}

#[test]
fn bilateral_promise_law_enforces_polarity_and_target_even_inside_scope() {
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Offer;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Triggered;

    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    // 1. External `+` offer from B targeting A:
    let b_offer_a = g.add_promise(Promise::fixed("B", Polarity::Plus, ["A"], Offer));
    // 2. External `+` offer from B targeting C ONLY, with A as silent listener in `scope`:
    let b_gift_c =
        g.add_promise(Promise::fixed("B", Polarity::Plus, ["C"], Offer).also_visible_to(["A"]));

    // Law I-c (Polarity / Conditional Promise Law):
    // A's `+` promise trying to observe EVERY promise from B CANNOT depend directly on B's `+` offer!
    let a_plus_greedy = g.add_promise(Promise::new(
        "A",
        Polarity::Plus,
        ["B"],
        |other| *other.promiser() == "B",
        |obs| (!obs.is_empty()).then_some(Triggered),
    ));

    // Law I-d (Target Enforcement — unsolicited imposition):
    // A's `-` promise targeting C ONLY (not B), trying to observe EVERY promise from B,
    // CANNOT be coerced by `b_offer_a`!
    let a_minus_targets_c = g.add_promise(Promise::new(
        "A",
        Polarity::Minus,
        ["C"],
        |other| *other.promiser() == "B",
        |obs| (!obs.is_empty()).then_some(Triggered),
    ));

    // Law I-d (Target Enforcement — scope \ target hijack blocked):
    // A's `-` promise targeting B specifically watching `b_gift_c` CANNOT hijack C's gift,
    // even though A CAN passively observe `b_gift_c` via `can_observe`!
    let a_hijack_gift = g.add_promise(Promise::new(
        "A",
        Polarity::Minus,
        ["B"],
        move |other| other.is(b_gift_c),
        |obs| (!obs.is_empty()).then_some(Triggered),
    ));

    // Valid bilateral `+` / `-` mutual-target binding succeeds cleanly:
    let a_accept_b = g.add_promise(Promise::new(
        "A",
        Polarity::Minus,
        ["B"],
        move |other| other.is(b_offer_a),
        |obs| (!obs.is_empty()).then_some(Triggered),
    ));

    assert!(g.can_observe(&"A", b_gift_c));
    assert!(!g.can_depend(a_plus_greedy, b_offer_a));
    assert!(!g.can_depend(a_minus_targets_c, b_offer_a));
    assert!(!g.can_depend(a_hijack_gift, b_gift_c));
    assert!(g.can_depend(a_accept_b, b_offer_a));

    let res = g.resolve_optimistic().expect("resolve");
    assert!(!res.is_active(a_plus_greedy));
    assert!(!res.is_active(a_minus_targets_c));
    assert!(!res.is_active(a_hijack_gift));
    assert_eq!(res.get(a_accept_b), Some(&Triggered));
}

#[test]
fn bidirectional_agent_protocol_is_acyclic_while_promise_cycles_are_rejected() {
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct NetLink;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct NetUse;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct DnsAnswer;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct DnsUse;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct TlsSession;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct CyclePayload;

    // Agent A <-> Agent B bidirectional protocol obeying the Conditional Promise Law:
    // `A:+net -> B:-use_net -> B:+dns -> A:-use_dns -> A:+tls` is a strict DAG (strata 0..4)!
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let a_net = g.add_promise(Promise::fixed("A", Polarity::Plus, ["B"], NetLink));
    let b_use_net = g.add_promise(when_all(
        "B",
        Polarity::Minus,
        &["A"],
        &["A"],
        vec![a_net.id()],
        NetUse,
    ));
    let b_dns = g.add_promise(when_all(
        "B",
        Polarity::Plus,
        &["A"],
        &["A"],
        vec![b_use_net.id()],
        DnsAnswer,
    ));
    let a_use_dns = g.add_promise(when_all(
        "A",
        Polarity::Minus,
        &["B"],
        &["B"],
        vec![b_dns.id()],
        DnsUse,
    ));
    let a_tls = g.add_promise(when_all(
        "A",
        Polarity::Plus,
        &["B"],
        &["B"],
        vec![a_use_dns.id()],
        TlsSession,
    ));

    let res = g.resolve_optimistic().expect("DAG must resolve");
    assert_eq!(res.len(), 5);
    assert!(!res.is_empty());
    assert_eq!(res.stratum(a_net), Some(0));
    assert_eq!(res.stratum(b_use_net), Some(1));
    assert_eq!(res.stratum(b_dns), Some(2));
    assert_eq!(res.stratum(a_use_dns), Some(3));
    assert_eq!(res.stratum(a_tls), Some(4));
    assert_eq!(res.get(a_tls), Some(&TlsSession));

    // Perturbing A:+net breaks A:+tls; reverse cone of A:+tls contains A:+net!
    let sst = project_sst(&g);
    let cone = sst.reverse_causal_cone(&SstNode::Promise(a_tls.id()));
    assert!(cone.contains(&SstNode::Promise(a_net.id())));
    let broken = g.resolve(|_, p| !p.is(a_net)).expect("resolve");
    assert!(!broken.is_active(a_tls));

    // Genuine bilateral 2-promise cycle (`A:+x <-> B:-y` both observing each other) is rejected!
    let mut cyc: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let x = cyc.add_promise(Promise::new(
        "A",
        Polarity::Plus,
        ["B"],
        |other| other.body_is::<CyclePayload>(),
        |obs| (!obs.is_empty()).then_some(CyclePayload),
    ));
    let y = cyc.add_promise(Promise::new(
        "B",
        Polarity::Minus,
        ["A"],
        |other| other.body_is::<CyclePayload>(),
        |obs| (!obs.is_empty()).then_some(CyclePayload),
    ));
    let err = cyc.stratify().expect_err("promise cycle must be rejected");
    assert!(err.cycle.contains(&x.id()) && err.cycle.contains(&y.id()));
}

#[test]
fn nested_opaque_chambers_block_piercing_and_enforce_containment_invariants() {
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    g.set_opaque("dc", true);
    g.set_opaque("raft", true);
    g.contain("dc", "rack").expect("dc -> rack"); // transparent rack inside opaque dc
    g.contain("rack", "raft").expect("rack -> raft");
    g.contain("raft", "n1").expect("raft -> n1");
    g.contain("raft", "n2").expect("raft -> n2");

    // Acyclicity & non-reparenting guards enforced by construction.
    assert_eq!(
        g.contain("n1", "n1"),
        Err(ContainmentError::SelfContainment("n1"))
    );
    assert!(matches!(
        g.contain("n1", "dc"),
        Err(ContainmentError::Cycle { .. })
    ));
    assert!(matches!(
        g.contain("dc", "n1"),
        Err(ContainmentError::AlreadyContained { .. })
    ));

    // Exact Opaque-Chamber assignments:
    assert_eq!(g.chamber_of("dc"), None);
    assert_eq!(g.chamber_of("rack"), Some(&"dc"));
    assert_eq!(g.chamber_of("raft"), Some(&"dc"));
    assert_eq!(g.chamber_of("n1"), Some(&"raft"));

    // Enclosing `dc` can observe `raft` surface, but CANNOT pierce `raft`'s opaque wall to `n1`!
    let n1_rep = g.add_promise(Promise::fixed(
        "n1",
        Polarity::Plus,
        ["raft", "dc"],
        "n1:rep",
    ));
    let raft_surf = g.add_promise(when_all(
        "raft",
        Polarity::Plus,
        &["dc"],
        &["dc"],
        vec![n1_rep.id()],
        "raft:kv",
    ));
    let dc_pierce = g.add_promise(when_all(
        "dc",
        Polarity::Minus,
        &["n1"],
        &["n1"],
        vec![n1_rep.id()],
        "dc:pierce",
    ));
    let dc_surface = g.add_promise(when_all(
        "dc",
        Polarity::Minus,
        &["raft"],
        &["raft"],
        vec![raft_surf.id()],
        "dc:use",
    ));

    assert!(!g.can_observe(&"dc", n1_rep));
    assert!(g.can_observe(&"raft", n1_rep));
    assert!(g.can_observe(&"dc", raft_surf));

    let res = g.resolve_optimistic().expect("resolve");
    assert!(res.is_active(dc_surface));
    assert!(!res.is_active(dc_pierce)); // blocked by opaque wall!

    let dir = directory_of(&g, &"raft");
    assert!(dir.is_opaque);
    assert_eq!(dir.interior_agents, BTreeSet::from(["n1", "n2"]));
    assert_eq!(dir.interior_promises, BTreeSet::from([n1_rep.id()]));
    assert_eq!(dir.surface_promises, BTreeSet::from([raft_surf.id()]));
}

#[test]
fn non_boolean_assessment_open_payloads_and_silent_listener_scope_vs_target() {
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Health {
        Healthy,
        Degraded,
        Broken,
    }
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct ServiceOffer(&'static str);
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct ClientBinding;

    let mut g: PromiseGraph<&'static str, Health> = PromiseGraph::new();
    g.add_agent("auditor");
    let offer = g.add_promise(
        Promise::fixed("svc", Polarity::Plus, ["app"], ServiceOffer("service-v2"))
            .also_visible_to(["auditor"]),
    );
    let consumer: PromiseHandle<ClientBinding> = g.add_promise(Promise::new(
        "app",
        Polarity::Minus,
        ["svc"],
        |other| other.body_is::<ServiceOffer>(),
        |obs| {
            obs.of::<ServiceOffer>()
                .any(|(_, o)| o.assessment == Health::Healthy)
                .then_some(ClientBinding)
        },
    ));
    // Silent listener in `scope \ target`: CAN observe via `can_observe`, CANNOT bind via `-`!
    let auditor_bind: PromiseHandle<ClientBinding> = g.add_promise(Promise::new(
        "auditor",
        Polarity::Minus,
        ["svc"],
        |other| other.body_is::<ServiceOffer>(),
        |obs| (!obs.is_empty()).then_some(ClientBinding),
    ));
    assert_eq!(g.lint().len(), 0);
    assert!(g.can_observe(&"auditor", offer));
    assert!(!g.can_depend(auditor_bind, offer));

    // Subjective assessment: `app` sees Degraded (refuses!), `auditor` sees Broken passively.
    let r = g
        .resolve(|obs, _| {
            if *obs == "auditor" {
                Health::Broken
            } else {
                Health::Degraded
            }
        })
        .expect("resolve");
    assert_eq!(r.get(offer), Some(&ServiceOffer("service-v2")));
    assert_eq!(r.get(consumer), None);
    assert_eq!(r.get(auditor_bind), None);
}

#[test]
fn static_lint_catches_scope_wall_unknown_agent_and_incomplete_info() {
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    g.set_opaque("vault", true);
    g.contain("vault", "secret_worker").expect("contain");

    // 1. Target outside scope + unknown agent
    g.add_promise(Promise::fixed("a", Polarity::Plus, ["b", "ghost"], "p_bad").with_scope(["a"]));
    // 2. Target behind opaque wall
    g.add_promise(Promise::fixed(
        "a",
        Polarity::Minus,
        ["secret_worker"],
        "p_wall",
    ));
    // 3. Complete information: `b:dep` is private to `b`, while `b:surf` depends on `b:dep` and targets `a`!
    let b_dep = g.add_promise(Promise::fixed("b", Polarity::Minus, ["b"], "b:dep"));
    g.add_promise(Promise::new(
        "b",
        Polarity::Plus,
        ["a"],
        move |other| other.is(b_dep),
        |obs| (!obs.iter().any(|o| o.assessment && o.is_active())).then_some("b:surf"),
    ));

    let diags = g.lint();
    assert!(
        diags
            .iter()
            .any(|d| matches!(d, Diagnostic::TargetOutsideScope { target: "b", .. }))
    );
    assert!(
        diags
            .iter()
            .any(|d| matches!(d, Diagnostic::UnknownAgent { agent: "ghost", .. }))
    );
    assert!(diags.iter().any(|d| matches!(
        d,
        Diagnostic::TargetBehindOpaqueWall {
            target: "secret_worker",
            ..
        }
    )));
    assert!(diags.iter().any(|d| matches!(
        d,
        Diagnostic::IncompleteInformation {
            blind_target: "a",
            ..
        }
    )));
}

#[test]
fn graph_merge_preserves_typed_handles_and_by_agent_queries() {
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct CellCharge(u32);
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct BankOutput(u32);

    let mut g1: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    g1.set_opaque("bank", true);
    g1.contain("bank", "c1").expect("contain");
    let h_cell = g1.add_promise(Promise::fixed(
        "c1",
        Polarity::Plus,
        ["bank"],
        CellCharge(800),
    ));

    let mut g2: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let h_bank = g2.add_promise(Promise::new(
        "bank",
        Polarity::Plus,
        ["load"],
        |other| other.body_is::<CellCharge>(),
        |obs| {
            let sum: u32 = obs
                .of::<CellCharge>()
                .filter(|(_, o)| o.assessment)
                .map(|(c, _)| c.0)
                .sum();
            (sum > 0).then_some(BankOutput(sum))
        },
    ));
    g2.add_agent("load");

    g1.merge(g2).expect("merge subgraphs");
    let res = g1.resolve_optimistic().expect("resolve merged");
    assert_eq!(res.get(h_cell), Some(&CellCharge(800)));
    assert_eq!(res.get(h_bank), Some(&BankOutput(800)));
    assert_eq!(res.by_agent(&"bank").count(), 1);
}

#[test]
fn strict_gamma_3_4_invariants_dual_links_kind_filtered_sources_and_coarse_graining() {
    let mut g = SstGraph::new();
    g.add_node("e1", NodeKind::Event).expect("add e1");
    g.add_node("e2", NodeKind::Event).expect("add e2");
    g.add_node("t1", NodeKind::Thing).expect("add t1");
    g.add_node("c1", NodeKind::Concept).expect("add c1");

    assert!(g.add_node("t1", NodeKind::Event).is_err());
    assert!(g.add_edge("t1", LinkKind::LeadsTo, "e1").is_err());
    assert!(g.add_edge("c1", LinkKind::Near, "t1").is_err());

    g.add_edge("e2", LinkKind::Follows, "e1").expect("dual -L");
    g.add_edge("e1", LinkKind::Contains, "t1").expect("e +C t");
    g.add_edge("t1", LinkKind::Expresses, "c1").expect("t +E c");

    assert_eq!(g.forward_causal_cone(&"e1"), BTreeSet::from(["e1", "e2"]));
    assert_eq!(g.reverse_causal_cone(&"e2"), BTreeSet::from(["e1", "e2"]));
    assert_eq!(g.sources(LinkKind::LeadsTo), BTreeSet::from(["e1"]));
    assert_eq!(g.sinks(LinkKind::LeadsTo), BTreeSet::from(["e2"]));

    let q = g
        .coarse_grain(|n| match *n {
            "e1" | "e2" => "E",
            other => other,
        })
        .expect("homogeneous coarse grain");
    assert_eq!(q.edges().len(), 2);
}

#[test]
fn l0_purity_boundary_contains_zero_domain_or_io_leakage() {
    let forbidden = [
        "std::fs",
        "std::net",
        "std::process",
        "nixconf",
        "nixos",
        "tailscale",
        "sops",
        "vaultwarden",
        "caddy",
        "systemd",
        "kubernetes",
        "terraform",
    ];
    let src_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut stack = vec![src_root];
    let mut checked = 0usize;
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                let text = fs::read_to_string(&path)
                    .expect("read rust source")
                    .to_ascii_lowercase();
                for token in forbidden {
                    assert!(
                        !text.contains(token),
                        "L0 purity violation in {}: found forbidden token {token:?}",
                        path.display()
                    );
                }
                checked = checked.saturating_add(1);
            }
        }
    }
    assert!(checked >= 5, "expected at least 5 source files in src/");
}

#[test]
fn transparent_plan_cache_handles_fast_paths_sweeps_walls_and_clones() {
    fn assert_send_sync<T: Send + Sync + Clone + core::fmt::Debug>() {}
    assert_send_sync::<PromiseGraph<&'static str, bool>>();

    // 1. Empty & all-Fixed fast paths.
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    assert!(g.stratify().expect("empty stratify").is_empty());
    assert!(g.resolve_optimistic().expect("empty resolve").is_empty());

    let offer = g.add_promise(Promise::fixed("a", Polarity::Plus, ["b"], 42u32));
    assert_eq!(
        g.stratify().expect("all-fixed stratify").get(&offer.id()),
        Some(&0)
    );
    let all_fixed_res = g.resolve_optimistic().expect("all-fixed resolve");
    assert_eq!(all_fixed_res.get(offer), Some(&42u32));
    assert_eq!(g.dependencies_of(offer), Vec::<baugr::PromiseId>::new());
    assert_eq!(project_sst(&g).edges().len(), 3);

    // 2. Mutator: `add_promise` invalidates cache; warm sweeps reuse cache accurately.
    let accept = g.add_promise(Promise::new(
        "b",
        Polarity::Minus,
        ["a"],
        move |o| o.is(offer),
        |obs| {
            obs.iter()
                .filter(|o| o.assessment)
                .find_map(|o| o.body::<u32>().copied())
                .map(|v| v.saturating_add(1))
        },
    ));
    let cold_opt = g
        .resolve_optimistic()
        .expect("cold resolve after add_promise");
    let warm_opt = g.resolve_optimistic().expect("warm resolve");
    assert_eq!(cold_opt.get(offer), Some(&42u32));
    assert_eq!(cold_opt.get(accept), Some(&43u32));
    assert_eq!(warm_opt.get(accept), Some(&43u32));
    assert_eq!(
        warm_opt.strata().collect::<Vec<_>>(),
        cold_opt.strata().collect::<Vec<_>>()
    );
    assert_eq!(
        warm_opt.by_agent(&"b").collect::<Vec<_>>(),
        vec![accept.id()]
    );
    assert_eq!(g.dependencies_of(accept), vec![offer.id()]);
    assert!(
        project_sst(&g)
            .reverse_causal_cone(&SstNode::Promise(accept.id()))
            .contains(&SstNode::Promise(offer.id()))
    );

    // Fault sweep on warm cache produces exact fault result.
    let fault = g
        .resolve(|obs, p| !(*obs == "b" && p.is(offer)))
        .expect("warm fault sweep");
    assert_eq!(fault.get(offer), Some(&42u32));
    assert_eq!(fault.get(accept), None);
    assert!(!fault.is_active(accept));

    // 3. `Clone` cache isolation: mutating a clone must not corrupt the original.
    let mut cloned = g.clone();
    let _extra = cloned.add_promise(Promise::fixed("c", Polarity::Plus, ["a"], 99u32));
    assert_eq!(g.stratify().expect("original strata").len(), 2);
    assert_eq!(cloned.stratify().expect("cloned strata").len(), 3);

    // 4. Mutators: `contain` + `set_opaque` invalidate cache (opaque wall severs dependency!).
    g.contain("vault", "a").expect("contain a in vault");
    g.set_opaque("vault", true);
    let walled = g.resolve_optimistic().expect("resolve after opaque wall");
    assert_eq!(walled.get(accept), None);
    assert_eq!(g.dependencies_of(accept), Vec::<baugr::PromiseId>::new());
    assert_eq!(walled.stratum(accept), Some(0));

    // Removing the opaque wall restores dependency & stratum 1.
    g.set_opaque("vault", false);
    let unwalled = g.resolve_optimistic().expect("resolve after unwall");
    assert_eq!(unwalled.get(accept), Some(&43u32));
    assert_eq!(unwalled.stratum(accept), Some(1));
}

#[test]
fn transparent_plan_cache_handles_add_agent_out_of_order_merge_and_cycles() {
    // 1. Mutator: `add_agent` invalidates cache (unregistered target becomes registered).
    let mut g_unreg: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let p_a = g_unreg.add_promise(Promise::fixed("x", Polarity::Plus, ["y"], 10u32));
    let _ = g_unreg.resolve_optimistic().expect("warm before add_agent");
    g_unreg.add_agent("y");
    assert!(g_unreg.agents().contains("y"));
    assert_eq!(
        g_unreg
            .resolve_optimistic()
            .expect("after add_agent")
            .get(p_a),
        Some(&10u32)
    );

    // 6. Mutator: out-of-order `merge` (merging older PromiseIds into newer graph) invalidates cache.
    let mut older: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let old_offer = older.add_promise(Promise::fixed("src", Polarity::Plus, ["dst"], 7u32));
    let mut newer: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let new_accept = newer.add_promise(Promise::new(
        "dst",
        Polarity::Minus,
        ["src"],
        move |o| o.is(old_offer),
        |obs| {
            obs.iter()
                .filter(|o| o.assessment)
                .find_map(|o| o.body::<u32>().copied())
                .map(|v| v.saturating_mul(2))
        },
    ));
    assert_eq!(
        newer
            .resolve_optimistic()
            .expect("before merge")
            .get(new_accept),
        None
    );
    newer.merge(older).expect("out-of-order merge");
    let merged_res = newer
        .resolve_optimistic()
        .expect("after out-of-order merge");
    assert_eq!(merged_res.get(old_offer), Some(&7u32));
    assert_eq!(merged_res.get(new_accept), Some(&14u32));
    assert_eq!(newer.dependencies_of(new_accept), vec![old_offer.id()]);

    // 7. Cyclic graph caches `CycleError`, `project_sst` still escapes cleanly, and walling recovers.
    let mut cyc: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let p1 = cyc.add_promise(Promise::new(
        "x",
        Polarity::Plus,
        ["y"],
        |o| *o.promiser() == "y",
        |_| Some(1u32),
    ));
    let p2 = cyc.add_promise(Promise::new(
        "y",
        Polarity::Minus,
        ["x"],
        move |o| o.is(p1),
        |_| Some(2u32),
    ));
    let err_cold = cyc.resolve_optimistic().expect_err("cold cycle error");
    let err_warm = cyc.stratify().expect_err("warm cached cycle error");
    assert_eq!(err_cold, err_warm);
    assert!(err_cold.cycle.contains(&p1.id()));
    assert!(err_cold.cycle.contains(&p2.id()));
    // `project_sst` escapes cleanly on cached cyclic graphs.
    let cyc_sst = project_sst(&cyc);
    assert!(
        cyc_sst
            .forward_causal_cone(&SstNode::Promise(p1.id()))
            .contains(&SstNode::Promise(p2.id()))
    );
    // Walling breaks the cycle and invalidates the cached error.
    cyc.contain("wall", "x").expect("contain x");
    cyc.set_opaque("wall", true);
    assert_eq!(
        cyc.resolve_optimistic()
            .expect("cycle broken by wall")
            .get(p1),
        Some(&1u32)
    );
}

#[test]
fn sst_causal_cache_invalidates_and_memoized_chamber_map_matches_chamber_of() {
    let mut sst: baugr::SstGraph<&'static str> = baugr::SstGraph::new();
    sst.add_node("e1", NodeKind::Event).expect("add e1");
    sst.add_node("e2", NodeKind::Event).expect("add e2");
    sst.add_node("t1", NodeKind::Thing).expect("add t1");
    sst.add_edge("e1", LinkKind::LeadsTo, "e2")
        .expect("e1 -> e2");

    // Warm causal cache (`J+` and `J-`) + non-Event reflexivity.
    assert_eq!(sst.forward_causal_cone(&"e1").len(), 2);
    assert_eq!(sst.reverse_causal_cone(&"e2").len(), 2);
    assert_eq!(sst.forward_causal_cone(&"t1").len(), 1);
    assert!(sst.forward_causal_cone(&"missing").is_empty());

    // Clone isolation + mutation invalidation via `add_node` + dual `Follows` edge.
    let snapshot = sst.clone();
    sst.add_node("e3", NodeKind::Event).expect("add e3");
    sst.add_edge("e3", LinkKind::Follows, "e2")
        .expect("e3 -L e2");
    assert_eq!(snapshot.forward_causal_cone(&"e1").len(), 2);
    assert_eq!(sst.forward_causal_cone(&"e1").len(), 3);
    assert_eq!(sst.reverse_causal_cone(&"e3").len(), 3);
    assert!(
        sst.reachable_along(&"e3", LinkKind::Follows, false)
            .contains("e1")
    );
    assert!(
        sst.reachable_along(&"e1", LinkKind::Follows, true)
            .contains("e3")
    );

    // Non-causal axis reachability (`Contains` + `Near`).
    sst.add_node("t2", NodeKind::Thing).expect("add t2");
    sst.add_edge("t1", LinkKind::Contains, "t2")
        .expect("t1 +C t2");
    assert!(
        sst.reachable_along(&"t1", LinkKind::Contains, false)
            .contains("t2")
    );
    assert!(
        sst.reachable_along(&"t2", LinkKind::Contains, true)
            .contains("t1")
    );

    // Deep nested mixed transparent/opaque containment: `chamber_map()` must match `chamber_of()`
    // across both the small-graph fast path (<= 32) and the dense memoized O(|A|) path (> 32).
    for n_agents in [16usize, 48usize] {
        let mut g: PromiseGraph<usize, bool> = PromiseGraph::new();
        for i in 0..n_agents {
            g.add_agent(i);
        }
        for i in 1..n_agents {
            g.contain(i.saturating_sub(1), i).expect("chain contain");
        }
        for op in (2..n_agents).step_by(5) {
            g.set_opaque(op, true);
        }
        let cmap = g.chamber_map();
        for i in 0..n_agents {
            assert_eq!(cmap.get(&i).and_then(|o| o.as_ref()), g.chamber_of(&i));
        }
    }
}

#[test]
fn observations_typed_accessors_and_also_visible_to_preserve_handles_and_targets() {
    let mut g: PromiseGraph<&'static str, u8> = PromiseGraph::new();
    g.add_agent("auditor");
    g.add_agent("witness");

    // 1. `also_visible_to` preserves `target`, keeps subset no-op minimal, chains, and extends `with_scope`.
    let p_noop = Promise::<_, u32, u8>::fixed("a", Polarity::Plus, ["b"], 10u32)
        .also_visible_to(["b"])
        .also_visible_to(core::iter::empty());
    assert_eq!(p_noop.scope(), p_noop.target());

    let p_ext = Promise::<_, u32, u8>::fixed("a", Polarity::Plus, ["b"], 20u32)
        .also_visible_to(["auditor"])
        .also_visible_to(["witness"]);
    assert!(p_ext.scope().contains("b"));
    assert!(p_ext.scope().contains("auditor"));
    assert!(p_ext.scope().contains("witness"));
    assert!(!p_ext.target().contains("auditor"));

    let p_after_with = Promise::<_, u32, u8>::fixed("a", Polarity::Plus, ["b"], 30u32)
        .with_scope(["auditor"])
        .also_visible_to(["witness"]);
    assert_eq!(
        p_after_with.scope().iter().copied().collect::<Vec<_>>(),
        vec!["auditor", "witness"]
    );

    // 2. Two distinct handles of the SAME payload type `u32` resolved independently via `obs.get(h)`!
    let primary = g.add_promise(p_noop);
    let secondary = g.add_promise(p_ext);
    let inactive = g.add_promise(Promise::new(
        "a",
        Polarity::Plus,
        ["b"],
        |_| false,
        |_| None::<u32>,
    ));

    let combined = g.add_promise(Promise::new(
        "b",
        Polarity::Minus,
        ["a"],
        move |other| other.is(primary) || other.is(secondary) || other.is(inactive),
        move |obs| {
            // `find` sees inactive entries; `get` returns `None` for inactive entries.
            assert!(obs.find(inactive).is_some_and(|o| !o.is_active()));
            assert!(obs.get(inactive).is_none());

            let (p_val, p_o) = obs.get(primary)?;
            let (s_val, s_o) = obs.get(secondary)?;
            assert!(p_o.is(primary) && p_o.id() == primary.id() && *p_o.promiser() == "a");
            assert_eq!(s_o.body_of(secondary), Some(s_val));
            assert_eq!(s_o.body_of(primary), None);

            let total_of: u32 = obs.of::<u32>().map(|(v, _)| *v).sum();
            assert_eq!(total_of, p_val.saturating_add(*s_val));
            assert_eq!(obs.as_slice().len(), 3);

            // Asymmetric weighted combination proves distinct handle identity even for identical `B = u32`.
            Some(
                p_val
                    .saturating_mul(u32::from(p_o.assessment))
                    .saturating_add(s_val.saturating_mul(u32::from(s_o.assessment))),
            )
        },
    ));

    assert!(g.can_observe(&"auditor", secondary));
    assert!(g.can_observe(&"witness", secondary));

    let res = g
        .resolve(|_, p| if p.is(primary) { 3 } else { 2 })
        .expect("resolve");
    assert_eq!(res.get(combined), Some(&70u32)); // 10*3 + 20*2 = 70
}
