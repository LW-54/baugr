//! Opaque 3-replica Raft cluster with emergent 2-of-3 durability quorum (`baugr` v0.7).
//!
//! Each promise is implemented separately with its own payload type (`ReplicaVote`,
//! `DurableWrites`, `AppReady`) — zero central enum!
//!
//! Run with: `cargo run --example raft`

use std::collections::BTreeSet;

use baugr::{Polarity, Promise, PromiseGraph, SstNode, directory_of, project_sst};

#[derive(Clone, Debug, PartialEq, Eq)]
struct ReplicaVote;

#[derive(Clone, Debug, PartialEq, Eq)]
struct DurableWrites {
    healthy_replicas: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AppReady;

fn replica_vote_promise(
    replica: &'static str,
    cluster: &'static str,
) -> Promise<&'static str, ReplicaVote, bool> {
    Promise::fixed(
        replica,
        Polarity::Plus,
        BTreeSet::from([cluster]),
        BTreeSet::from([cluster]),
        ReplicaVote,
    )
}

fn cluster_durable_promise(
    cluster: &'static str,
    client: &'static str,
    quorum: usize,
) -> Promise<&'static str, DurableWrites, bool> {
    Promise::new(
        cluster,
        Polarity::Plus,
        BTreeSet::from([client]),
        BTreeSet::from([client]),
        move |other| {
            other.polarity() == Polarity::Plus
                && other.target().contains(&cluster)
                && other.body_is::<ReplicaVote>()
        },
        move |observed| {
            let healthy = observed
                .iter()
                .filter(|o| o.assessment && o.body::<ReplicaVote>().is_some())
                .count();
            (healthy >= quorum).then_some(DurableWrites {
                healthy_replicas: healthy,
            })
        },
    )
}

fn app_ready_promise(
    app: &'static str,
    target: &'static str,
) -> Promise<&'static str, AppReady, bool> {
    Promise::new(
        app,
        Polarity::Minus,
        BTreeSet::from([target]),
        BTreeSet::from([target]),
        move |other| {
            other.polarity() == Polarity::Plus
                && *other.promiser() == target
                && other.target().contains(&app)
                && (other.body_is::<DurableWrites>() || other.body_is::<ReplicaVote>())
        },
        |observed| {
            observed
                .iter()
                .any(|o| o.assessment && o.is_active())
                .then_some(AppReady)
        },
    )
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
    g.set_opaque("raft", true);
    for replica in ["n1", "n2", "n3"] {
        g.contain("raft", replica)?;
        g.add_promise(replica_vote_promise(replica, "raft"));
    }

    g.add_promise(cluster_durable_promise("raft", "app", 2));
    let app_ready = g.add_promise(app_ready_promise("app", "raft"));
    // External attempt to pierce opaque `raft` directly into `n1`:
    let app_pierce = g.add_promise(app_ready_promise("app", "n1"));

    // 1 replica down (2/3 alive) -> quorum survives, app ready, piercing blocked!
    let one_down = g.resolve(|obs, p| !(*obs == "raft" && *p.promiser() == "n1"))?;
    if one_down.get(&app_ready) != Some(&AppReady) || one_down.is_active(app_pierce) {
        return Err("expected 2/3 quorum to hold and piercing to stay blocked".into());
    }

    // 2 replicas down (1/3 alive) -> quorum lost, app stops cleanly!
    let two_down = g.resolve(|obs, p| !(*obs == "raft" && matches!(*p.promiser(), "n1" | "n2")))?;
    if two_down.is_active(app_ready) {
        return Err("expected 1/3 replicas to lose quorum".into());
    }

    let dir = directory_of(&g, &"raft");
    let cone = project_sst(&g).reverse_causal_cone(&SstNode::Promise(app_ready.id()));

    println!(
        "2/3 replicas up -> app ready: {}",
        one_down.is_active(app_ready)
    );
    println!(
        "1/3 replicas up -> app ready: {}",
        two_down.is_active(app_ready)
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
