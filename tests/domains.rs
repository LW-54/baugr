//! Cross-domain integration tests & L0 purity boundary guards for `baugr` v0.7:
//! 1. Bidirectional agent protocols (`A:net -> B:dns -> A:tls`, acyclic at promise level) & F1 cycle rejection
//! 2. Nested Russian-doll opaque chambers, O(1) chamber queries, blocked piercing & event-horizon cuts
//! 3. Open heterogeneous per-promise payloads + non-boolean assessments (`Health`) + silent listeners (`scope \ target`)
//! 4. Composable subgraph `merge` preserving typed `PromiseHandle<B>` & `by_agent` queries
//! 5. Structural `lint()` diagnostics (`TargetOutsideScope`, `TargetBehindOpaqueWall`, `UnknownAgent`, `IncompleteInformation`)
//! 6. Strict γ(3,4) Semantic Spacetime invariants, dual-link cones, kind-filtered sources/sinks & `coarse_grain`
//! 7. L0 purity guard (zero domain leakage or OS I/O inside `src/`)

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use baugr::{
    ContainmentError, Diagnostic, LinkKind, NodeKind, Polarity, Promise, PromiseGraph,
    PromiseHandle, SstGraph, SstNode, directory_of, project_sst,
};

fn set(items: &[&'static str]) -> BTreeSet<&'static str> {
    items.iter().copied().collect()
}

fn when_all<B: Clone + Send + Sync + 'static>(
    promiser: &'static str,
    polarity: Polarity,
    target: &[&'static str],
    scope: &[&'static str],
    deps: Vec<baugr::PromiseId>,
    body: B,
) -> Promise<&'static str, B, bool> {
    let dep_set: BTreeSet<baugr::PromiseId> = deps.into_iter().collect();
    let expected = dep_set.len();
    Promise::new(
        promiser,
        polarity,
        set(target),
        set(scope),
        move |other| dep_set.contains(&other.id()),
        move |obs| {
            (obs.len() == expected && obs.iter().all(|o| o.assessment && o.is_active()))
                .then(|| body.clone())
        },
    )
}

#[test]
fn bidirectional_agent_protocol_is_acyclic_while_promise_cycles_are_rejected() {
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct NetLink;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct DnsAnswer;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct TlsSession;
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct CyclePayload;

    // Agent A <-> Agent B bidirectional protocol: `A:net -> B:dns -> A:tls` is a strict DAG!
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let a_net = g.add_promise(Promise::fixed(
        "A",
        Polarity::Plus,
        set(&["B"]),
        set(&["B"]),
        NetLink,
    ));
    let b_dns = g.add_promise(when_all(
        "B",
        Polarity::Plus,
        &["A"],
        &["A"],
        vec![a_net.id()],
        DnsAnswer,
    ));
    let a_tls = g.add_promise(when_all(
        "A",
        Polarity::Plus,
        &["B"],
        &["B"],
        vec![b_dns.id()],
        TlsSession,
    ));

    let res = g.resolve_optimistic().expect("DAG must resolve");
    assert_eq!(res.strata.get(&a_net.id()), Some(&0));
    assert_eq!(res.strata.get(&b_dns.id()), Some(&1));
    assert_eq!(res.strata.get(&a_tls.id()), Some(&2));
    assert_eq!(res.get(&a_tls), Some(&TlsSession));

    // Perturbing A:net breaks B:dns and A:tls; reverse cone of A:tls contains A:net!
    let sst = project_sst(&g);
    let cone = sst.reverse_causal_cone(&SstNode::Promise(a_tls.id()));
    assert!(cone.contains(&SstNode::Promise(a_net.id())));
    let broken = g.resolve(|_, p| !p.is(&a_net)).expect("resolve");
    assert!(!broken.is_active(a_tls));

    // Genuine 2-promise cycle `x <-> y` is rejected under F1!
    let mut cyc: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let x = cyc.add_promise(Promise::new(
        "A",
        Polarity::Plus,
        set(&["B"]),
        set(&["B"]),
        |other| other.body_is::<CyclePayload>(),
        |obs| (!obs.is_empty()).then_some(CyclePayload),
    ));
    let y = cyc.add_promise(Promise::new(
        "B",
        Polarity::Plus,
        set(&["A"]),
        set(&["A"]),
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
        set(&["raft", "dc"]),
        set(&["raft", "dc"]),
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
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct AuditLog(&'static str);

    let mut g: PromiseGraph<&'static str, Health> = PromiseGraph::new();
    g.add_promise(Promise::fixed(
        "svc",
        Polarity::Plus,
        set(&["app"]),
        set(&["app", "auditor"]),
        ServiceOffer("service-v2"),
    ));
    let consumer: PromiseHandle<ClientBinding> = g.add_promise(Promise::new(
        "app",
        Polarity::Minus,
        set(&["svc"]),
        set(&["svc"]),
        |other| other.polarity() == Polarity::Plus && other.body_is::<ServiceOffer>(),
        |obs| {
            obs.iter()
                .any(|o| {
                    o.promise.target().contains(&"app")
                        && o.body::<ServiceOffer>().is_some()
                        && o.assessment == Health::Healthy
                })
                .then_some(ClientBinding)
        },
    ));
    // Silent listener: NOT in `target`, observes via `scope` and emits its OWN `AuditLog` type!
    let auditor: PromiseHandle<AuditLog> = g.add_promise(Promise::new(
        "auditor",
        Polarity::Plus,
        set(&["auditor"]),
        set(&["auditor"]),
        |other| other.polarity() == Polarity::Plus && other.body_is::<ServiceOffer>(),
        |obs| {
            obs.iter().find_map(|o| {
                o.body::<ServiceOffer>().map(|_| match o.assessment {
                    Health::Healthy => AuditLog("log:healthy"),
                    Health::Degraded => AuditLog("log:degraded"),
                    Health::Broken => AuditLog("log:broken"),
                })
            })
        },
    ));
    assert_eq!(g.lint().len(), 0);

    // Subjective disagreement: `app` sees Degraded (refuses!), `auditor` sees Broken (logs it!).
    let r = g
        .resolve(|obs, _| {
            if *obs == "auditor" {
                Health::Broken
            } else {
                Health::Degraded
            }
        })
        .expect("resolve");
    assert_eq!(r.get(&consumer), None);
    assert_eq!(r.get(&auditor), Some(&AuditLog("log:broken")));
}

#[test]
fn static_lint_catches_scope_wall_unknown_agent_and_incomplete_info() {
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    g.set_opaque("vault", true);
    g.contain("vault", "secret_worker").expect("contain");

    // 1. Target outside scope + unknown agent
    g.add_promise(Promise::fixed(
        "a",
        Polarity::Plus,
        set(&["b", "ghost"]),
        set(&["a"]),
        "p_bad",
    ));
    // 2. Target behind opaque wall
    g.add_promise(Promise::fixed(
        "a",
        Polarity::Minus,
        set(&["secret_worker"]),
        set(&["secret_worker"]),
        "p_wall",
    ));
    // 3. Complete information: `b:dep` is private to `b`, while `b:surf` depends on `b:dep` and targets `a`!
    let b_dep = g.add_promise(Promise::fixed(
        "b",
        Polarity::Minus,
        set(&["b"]),
        set(&["b"]),
        "b:dep",
    ));
    g.add_promise(Promise::new(
        "b",
        Polarity::Plus,
        set(&["a"]),
        set(&["a"]),
        move |other| other.is(&b_dep),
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
        set(&["bank"]),
        set(&["bank"]),
        CellCharge(800),
    ));

    let mut g2: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    let h_bank = g2.add_promise(Promise::new(
        "bank",
        Polarity::Plus,
        set(&["load"]),
        set(&["load"]),
        |other| other.body_is::<CellCharge>(),
        |obs: &[baugr::Observed<'_, _, bool>]| {
            let sum: u32 = obs
                .iter()
                .filter_map(|o| o.assessment.then(|| o.body::<CellCharge>().map(|c| c.0))?)
                .sum();
            (sum > 0).then_some(BankOutput(sum))
        },
    ));
    g2.add_agent("load");

    g1.merge(g2).expect("merge subgraphs");
    let res = g1.resolve_optimistic().expect("resolve merged");
    assert_eq!(res.get(&h_cell), Some(&CellCharge(800)));
    assert_eq!(res.get(&h_bank), Some(&BankOutput(800)));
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
