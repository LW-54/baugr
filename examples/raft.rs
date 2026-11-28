//! Opaque Raft consensus superagent with 2-of-3 emergent surface durability,
//! blocked piercing, coarse-graining directory, and reverse light-cone isolation (`baugr` v0.6).
//!
//! Run with: `cargo run --example raft`

use std::collections::BTreeSet;

use baugr::{Polarity, Promise, PromiseGraph, SstNode, directory_of, project_sst};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum RaftAgent {
    Cluster(&'static str),
    Replica(&'static str),
    Client(&'static str),
    Metrics(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum RaftKind {
    Replicate,
    DurableQuorum { min_replicas: usize },
    UseDurable,
    AppReady,
    AttemptPierce,
    ScrapeMetrics,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct RaftPromise {
    promiser: RaftAgent,
    polarity: Polarity,
    target: BTreeSet<RaftAgent>,
    scope: BTreeSet<RaftAgent>,
    kind: RaftKind,
}

impl Promise for RaftPromise {
    type Agent = RaftAgent;
    type Body = &'static str;
    type Assessment = bool;

    fn promiser(&self) -> &RaftAgent {
        &self.promiser
    }

    fn polarity(&self) -> Polarity {
        self.polarity
    }

    fn target(&self) -> &BTreeSet<RaftAgent> {
        &self.target
    }

    fn scope(&self) -> &BTreeSet<RaftAgent> {
        &self.scope
    }

    fn observes(&self, other: &Self) -> bool {
        if other == self {
            return false;
        }
        match self.kind {
            RaftKind::Replicate | RaftKind::ScrapeMetrics => false,
            RaftKind::DurableQuorum { .. } => {
                other.kind == RaftKind::Replicate && other.target.contains(&self.promiser)
            }
            RaftKind::UseDurable => {
                other.polarity == Polarity::Plus
                    && matches!(other.kind, RaftKind::DurableQuorum { .. })
                    && self.target.contains(&other.promiser)
            }
            RaftKind::AppReady => {
                other.promiser == self.promiser && other.kind == RaftKind::UseDurable
            }
            RaftKind::AttemptPierce => {
                other.kind == RaftKind::Replicate && self.target.contains(&other.promiser)
            }
        }
    }

    fn eval(&self, observed: &[(&Self, Option<&&'static str>, bool)]) -> Option<&'static str> {
        match self.kind {
            RaftKind::Replicate => Some("log-replicated"),
            RaftKind::ScrapeMetrics => Some("metrics-ok"),
            RaftKind::DurableQuorum { min_replicas } => {
                let kept = observed
                    .iter()
                    .filter(|(_, body, ok)| body.is_some() && *ok)
                    .count();
                (kept >= min_replicas).then_some("durable-kv")
            }
            RaftKind::UseDurable => observed
                .iter()
                .any(|(_, body, ok)| body.is_some() && *ok)
                .then_some("using-kv"),
            RaftKind::AppReady => observed
                .iter()
                .any(|(_, body, ok)| body.is_some() && *ok)
                .then_some("app-ready"),
            RaftKind::AttemptPierce => observed
                .iter()
                .any(|(_, body, ok)| body.is_some() && *ok)
                .then_some("pierced"),
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let raft = RaftAgent::Cluster("raft");
    let n1 = RaftAgent::Replica("n1");
    let n2 = RaftAgent::Replica("n2");
    let n3 = RaftAgent::Replica("n3");
    let client = RaftAgent::Client("client");
    let metrics = RaftAgent::Metrics("metrics");

    let mut g = PromiseGraph::new();
    g.set_opaque(raft.clone(), true);
    for r in [&n1, &n2, &n3] {
        g.contain(raft.clone(), r.clone())?;
        g.add_promise(RaftPromise {
            promiser: r.clone(),
            polarity: Polarity::Plus,
            target: BTreeSet::from([raft.clone()]),
            scope: BTreeSet::from([raft.clone()]),
            kind: RaftKind::Replicate,
        });
    }

    let surface_kv = RaftPromise {
        promiser: raft.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([client.clone()]),
        scope: BTreeSet::from([client.clone()]),
        kind: RaftKind::DurableQuorum { min_replicas: 2 },
    };
    g.add_promise(surface_kv);

    let use_kv = RaftPromise {
        promiser: client.clone(),
        polarity: Polarity::Minus,
        target: BTreeSet::from([raft.clone()]),
        scope: BTreeSet::from([raft.clone()]),
        kind: RaftKind::UseDurable,
    };
    g.add_promise(use_kv);

    let app_ready = RaftPromise {
        promiser: client.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([client.clone()]),
        scope: BTreeSet::from([client.clone()]),
        kind: RaftKind::AppReady,
    };
    g.add_promise(app_ready.clone());

    let pierce = RaftPromise {
        promiser: client,
        polarity: Polarity::Minus,
        target: BTreeSet::from([n1.clone()]),
        scope: BTreeSet::from([n1.clone()]),
        kind: RaftKind::AttemptPierce,
    };
    g.add_promise(pierce.clone());

    let scrape = RaftPromise {
        promiser: metrics.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([metrics.clone()]),
        scope: BTreeSet::from([metrics]),
        kind: RaftKind::ScrapeMetrics,
    };
    g.add_promise(scrape.clone());

    // 2/3 replicas healthy (`n1` crashed) -> quorum holds, piercing blocked!
    let two_of_three = g.resolve(|_, p| p.promiser != n1)?;
    if !two_of_three.is_active(&app_ready) || two_of_three.is_active(&pierce) {
        return Err("expected 2/3 quorum ready and piercing blocked".into());
    }

    // 1/3 replicas healthy (`n1` and `n2` crashed) -> quorum fails!
    let one_of_three = g.resolve(|_, p| p.promiser != n1 && p.promiser != n2)?;
    if one_of_three.is_active(&app_ready) {
        return Err("expected 1/3 quorum to fail".into());
    }

    let sst = project_sst(&g);
    let cone = sst.reverse_causal_cone(&SstNode::Promise(app_ready.clone()));
    if cone.contains(&SstNode::Promise(scrape)) {
        return Err("unrelated metrics entered reverse light cone".into());
    }
    let dir = directory_of(&g, &raft);

    println!(
        "2/3 replicas up -> app ready: {}",
        two_of_three.is_active(&app_ready)
    );
    println!(
        "1/3 replicas up -> app ready: {}",
        one_of_three.is_active(&app_ready)
    );
    println!(
        "Superagent directory: opaque={}, interior_agents={}, interior_promises={}, surface_promises={}",
        dir.is_opaque,
        dir.interior_agents.len(),
        dir.interior_promises.len(),
        dir.surface_promises.len(),
    );
    println!("Reverse causal cone J⁻(app_ready): {} nodes", cone.len());
    Ok(())
}
