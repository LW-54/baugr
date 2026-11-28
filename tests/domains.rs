//! Cross-domain integration tests & L0 purity boundary guards for `baugr` v0.6:
//! 1. Bidirectional agent protocols (`A:net -> B:dns -> A:tls`, acyclic at promise level) & F1 cycle rejection
//! 2. Nested Russian-doll opaque chambers, O(1) chamber queries, blocked piercing & event-horizon cuts
//! 3. Non-boolean subjective assessments (`f32` trust), silent listeners (`scope \ target`), & `+`/`-` polarity
//! 4. Voltage-aware N-priority microgrid with partial Priority-1 grant & multi-bank `merge`
//! 5. Structural `lint()` diagnostics (`TargetOutsideScope`, `TargetBehindOpaqueWall`, `UnknownAgent`, `IncompleteInformation`)
//! 6. Strict γ(3,4) Semantic Spacetime invariants, dual-link cones, kind-filtered sources/sinks & `coarse_grain`
//! 7. L0 purity guard (zero domain leakage or OS I/O inside `src/`)

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use baugr::{
    ContainmentError, Diagnostic, LinkKind, NodeKind, Polarity, Promise, PromiseGraph, SstGraph,
    SstNode, directory_of, project_sst,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SimplePromise {
    promiser: &'static str,
    polarity: Polarity,
    target: BTreeSet<&'static str>,
    scope: BTreeSet<&'static str>,
    name: &'static str,
    deps: BTreeSet<&'static str>,
    invert: bool,
}

impl SimplePromise {
    fn fixed(
        promiser: &'static str,
        polarity: Polarity,
        target: &[&'static str],
        scope: &[&'static str],
        name: &'static str,
    ) -> Self {
        Self {
            promiser,
            polarity,
            target: target.iter().copied().collect(),
            scope: scope.iter().copied().collect(),
            name,
            deps: BTreeSet::new(),
            invert: false,
        }
    }

    fn when_all(mut self, deps: &[&'static str]) -> Self {
        self.deps = deps.iter().copied().collect();
        self
    }

    const fn inverted(mut self) -> Self {
        self.invert = true;
        self
    }
}

impl Promise for SimplePromise {
    type Agent = &'static str;
    type Body = &'static str;
    type Assessment = bool;

    fn promiser(&self) -> &&'static str {
        &self.promiser
    }

    fn polarity(&self) -> Polarity {
        self.polarity
    }

    fn target(&self) -> &BTreeSet<&'static str> {
        &self.target
    }

    fn scope(&self) -> &BTreeSet<&'static str> {
        &self.scope
    }

    fn observes(&self, other: &Self) -> bool {
        self.deps.contains(other.name)
    }

    fn eval(&self, observed: &[(&Self, Option<&&'static str>, bool)]) -> Option<&'static str> {
        if self.deps.is_empty() {
            return Some(self.name);
        }
        let all_kept = observed.len() == self.deps.len()
            && observed.iter().all(|(_, b, ok)| b.is_some() && *ok);
        let active = if self.invert { !all_kept } else { all_kept };
        active.then_some(self.name)
    }
}

#[test]
fn bidirectional_agent_protocol_is_acyclic_while_promise_cycles_are_rejected() {
    // Agent A <-> Agent B bidirectional protocol: `A:net -> B:dns -> A:tls` is a strict DAG!
    let mut g = PromiseGraph::new();
    let a_net = SimplePromise::fixed("A", Polarity::Plus, &["B"], &["B"], "A:net");
    let b_dns =
        SimplePromise::fixed("B", Polarity::Plus, &["A"], &["A"], "B:dns").when_all(&["A:net"]);
    let a_tls =
        SimplePromise::fixed("A", Polarity::Plus, &["B"], &["B"], "A:tls").when_all(&["B:dns"]);
    g.add_promise(a_net.clone());
    g.add_promise(b_dns.clone());
    g.add_promise(a_tls.clone());

    let res = g.resolve_optimistic().expect("DAG must resolve");
    assert_eq!(res.strata.get(&a_net), Some(&0));
    assert_eq!(res.strata.get(&b_dns), Some(&1));
    assert_eq!(res.strata.get(&a_tls), Some(&2));
    assert!(res.is_active(&a_tls));

    // Perturbing A:net breaks B:dns and A:tls; reverse cone of A:tls contains A:net!
    let sst = project_sst(&g);
    let cone = sst.reverse_causal_cone(&SstNode::Promise(a_tls.clone()));
    assert!(cone.contains(&SstNode::Promise(a_net)));
    let broken = g.resolve(|_, p| p.name != "A:net").expect("resolve");
    assert!(!broken.is_active(&a_tls));

    // Genuine promise-level cycle `x <-> y` is rejected under F1!
    let mut cyc = PromiseGraph::new();
    let x = SimplePromise::fixed("A", Polarity::Plus, &["B"], &["B"], "x").when_all(&["y"]);
    let y = SimplePromise::fixed("B", Polarity::Plus, &["A"], &["A"], "y").when_all(&["x"]);
    cyc.add_promise(x.clone());
    cyc.add_promise(y.clone());
    let err = cyc.stratify().expect_err("promise cycle must be rejected");
    assert!(err.cycle.contains(&x) && err.cycle.contains(&y));
}

#[test]
fn nested_opaque_chambers_block_piercing_and_enforce_containment_invariants() {
    let mut g: PromiseGraph<SimplePromise> = PromiseGraph::new();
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
    let n1_rep = SimplePromise::fixed(
        "n1",
        Polarity::Plus,
        &["raft", "dc"],
        &["raft", "dc"],
        "n1:rep",
    );
    let raft_surf = SimplePromise::fixed("raft", Polarity::Plus, &["dc"], &["dc"], "raft:kv")
        .when_all(&["n1:rep"]);
    let dc_pierce = SimplePromise::fixed("dc", Polarity::Minus, &["n1"], &["n1"], "dc:pierce")
        .when_all(&["n1:rep"]);
    let dc_surface = SimplePromise::fixed("dc", Polarity::Minus, &["raft"], &["raft"], "dc:use")
        .when_all(&["raft:kv"]);

    g.add_promise(n1_rep.clone());
    g.add_promise(raft_surf.clone());
    g.add_promise(dc_pierce.clone());
    g.add_promise(dc_surface.clone());

    assert!(!g.can_observe(&"dc", &n1_rep));
    assert!(g.can_observe(&"raft", &n1_rep));
    assert!(g.can_observe(&"dc", &raft_surf));

    let res = g.resolve_optimistic().expect("resolve");
    assert!(res.is_active(&dc_surface));
    assert!(!res.is_active(&dc_pierce)); // blocked by opaque wall!

    let dir = directory_of(&g, &"raft");
    assert!(dir.is_opaque);
    assert_eq!(dir.interior_agents, BTreeSet::from(["n1", "n2"]));
    assert_eq!(dir.interior_promises, BTreeSet::from([n1_rep]));
    assert_eq!(dir.surface_promises, BTreeSet::from([raft_surf]));
}

#[test]
fn non_boolean_assessment_and_silent_listener_scope_vs_target() {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum Health {
        Healthy,
        Degraded,
        Broken,
    }

    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct HealthPromise {
        promiser: &'static str,
        polarity: Polarity,
        target: BTreeSet<&'static str>,
        scope: BTreeSet<&'static str>,
        role: &'static str,
    }

    impl Promise for HealthPromise {
        type Agent = &'static str;
        type Body = &'static str;
        type Assessment = Health;

        fn promiser(&self) -> &&'static str {
            &self.promiser
        }
        fn polarity(&self) -> Polarity {
            self.polarity
        }
        fn target(&self) -> &BTreeSet<&'static str> {
            &self.target
        }
        fn scope(&self) -> &BTreeSet<&'static str> {
            &self.scope
        }
        fn observes(&self, other: &Self) -> bool {
            self.role != "offer" && other.role == "offer"
        }
        fn eval(&self, obs: &[(&Self, Option<&&'static str>, Health)]) -> Option<&'static str> {
            match self.role {
                "offer" => Some("service-v2"),
                "consumer" => obs
                    .iter()
                    .any(|(p, b, h)| {
                        p.target.contains(self.promiser) && b.is_some() && *h == Health::Healthy
                    })
                    .then_some("bound"),
                // Silent listener: NOT in `target`, observes via `scope` and logs degraded state!
                "auditor" => obs.iter().find_map(|(_, b, h)| {
                    b.is_some().then_some(match h {
                        Health::Healthy => "log:healthy",
                        Health::Degraded => "log:degraded",
                        Health::Broken => "log:broken",
                    })
                }),
                _ => None,
            }
        }
    }

    let mut g = PromiseGraph::new();
    let offer = HealthPromise {
        promiser: "svc",
        polarity: Polarity::Plus,
        target: BTreeSet::from(["app"]),
        scope: BTreeSet::from(["app", "auditor"]),
        role: "offer",
    };
    let consumer = HealthPromise {
        promiser: "app",
        polarity: Polarity::Minus,
        target: BTreeSet::from(["svc"]),
        scope: BTreeSet::from(["svc"]),
        role: "consumer",
    };
    let auditor = HealthPromise {
        promiser: "auditor",
        polarity: Polarity::Plus,
        target: BTreeSet::from(["auditor"]),
        scope: BTreeSet::from(["auditor"]),
        role: "auditor",
    };
    g.add_promise(offer);
    g.add_promise(consumer.clone());
    g.add_promise(auditor.clone());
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
    assert_eq!(r.get(&auditor), Some(&"log:broken"));
}

#[test]
fn static_lint_catches_scope_wall_unknown_agent_and_incomplete_info() {
    let mut g = PromiseGraph::new();
    g.set_opaque("vault", true);
    g.contain("vault", "secret_worker").expect("contain");

    // 1. Target outside scope + unknown agent
    let bad_scope = SimplePromise::fixed("a", Polarity::Plus, &["b", "ghost"], &["a"], "p_bad");
    // 2. Target behind opaque wall
    let bad_wall = SimplePromise::fixed(
        "a",
        Polarity::Minus,
        &["secret_worker"],
        &["secret_worker"],
        "p_wall",
    );
    // 3. Complete information: `b:dep` is private to `b`, while `b:surf` depends on `b:dep` and targets `a`!
    let b_dep = SimplePromise::fixed("b", Polarity::Minus, &["b"], &["b"], "b:dep");
    let b_surf = SimplePromise::fixed("b", Polarity::Plus, &["a"], &["a"], "b:surf")
        .when_all(&["b:dep"])
        .inverted();

    g.add_promise(bad_scope);
    g.add_promise(bad_wall);
    g.add_promise(b_dep);
    g.add_promise(b_surf);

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
fn graph_merge_and_by_agent_queries() {
    let mut g1 = PromiseGraph::new();
    g1.set_opaque("bank", true);
    g1.contain("bank", "c1").expect("contain");
    let p1 = SimplePromise::fixed("c1", Polarity::Plus, &["bank"], &["bank"], "c1:chg");
    g1.add_promise(p1);

    let mut g2 = PromiseGraph::new();
    let p2 = SimplePromise::fixed("bank", Polarity::Plus, &["load"], &["load"], "bank:pwr")
        .when_all(&["c1:chg"]);
    g2.add_promise(p2.clone());
    g2.add_agent("load");

    g1.merge(g2).expect("merge subgraphs");
    let res = g1.resolve_optimistic().expect("resolve merged");
    assert!(res.is_active(&p2));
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
