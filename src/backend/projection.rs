//! Cross-cutting backend realization of canonical functor `Φ : PromiseGraph -> γ(3,4)`
//! and superagent `directory_of` (directly bridges `PromiseGraphCore` and `SstGraphCore`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::backend::promise::PromiseGraphCore;
use crate::backend::spacetime::SstGraphCore;
use crate::projection::{CoarseGrainingDirectory, SstNode};
use crate::promise::PromiseId;
use crate::spacetime::{LinkKind, NodeKind, SstEdge};

pub fn project_sst<A: Ord + Clone, V>(
    graph: &PromiseGraphCore<A, V>,
) -> SstGraphCore<SstNode<A, PromiseId>> {
    // Well-formedness of every node & edge emitted here is formally proved by
    // Lean 4 theorem `projectSst_wellFormed` (`lean/Baugr/Projection.lean`).
    // Chaining `Agent < Promise < Intent` yields a strictly sorted sequence so
    // `BTreeMap::from_iter` builds packed leaves in O(V) with zero tree searches.
    let nodes: BTreeMap<SstNode<A, PromiseId>, NodeKind> = graph
        .agents()
        .iter()
        .map(|a| (SstNode::Agent(a.clone()), NodeKind::Thing))
        .chain(
            graph
                .promises()
                .map(|p| (SstNode::Promise(p.id()), NodeKind::Event)),
        )
        .chain(
            graph
                .promises()
                .map(|p| (SstNode::Intent(p.id()), NodeKind::Concept)),
        )
        .collect();

    let n_promises = graph.promise_count();
    let mut present_links = 0u8;
    if !graph.parents().is_empty() {
        present_links |= LinkKind::Contains.bit();
    }
    if n_promises > 0 {
        present_links |= LinkKind::Contains.bit() | LinkKind::Expresses.bit();
    }
    let mut dep_edges: Vec<(PromiseId, PromiseId)> = Vec::new();
    graph.visit_all_dependencies(|dep, p_id| dep_edges.push((dep, p_id)));
    if !dep_edges.is_empty() {
        present_links |= LinkKind::LeadsTo.bit();
    }

    let edges: BTreeSet<SstEdge<SstNode<A, PromiseId>>> = graph
        .parents()
        .iter()
        .map(|(child, par)| SstEdge {
            src: SstNode::Agent(par.clone()),
            kind: LinkKind::Contains,
            dst: SstNode::Agent(child.clone()),
        })
        .chain(graph.promises().map(|p| SstEdge {
            src: SstNode::Agent(p.promiser().clone()),
            kind: LinkKind::Expresses,
            dst: SstNode::Intent(p.id()),
        }))
        .chain(dep_edges.into_iter().map(|(dep, p_id)| SstEdge {
            src: SstNode::Promise(dep),
            kind: LinkKind::LeadsTo,
            dst: SstNode::Promise(p_id),
        }))
        .chain(graph.promises().flat_map(|p| {
            let p_id = p.id();
            [
                SstEdge {
                    src: SstNode::Promise(p_id),
                    kind: LinkKind::Contains,
                    dst: SstNode::Agent(p.promiser().clone()),
                },
                SstEdge {
                    src: SstNode::Promise(p_id),
                    kind: LinkKind::Expresses,
                    dst: SstNode::Intent(p_id),
                },
            ]
        }))
        .collect();
    SstGraphCore::from_parts_unchecked(nodes, edges, present_links)
}

pub fn directory_of<A: Ord + Clone, V>(
    graph: &PromiseGraphCore<A, V>,
    superagent: &A,
) -> CoarseGrainingDirectory<A, PromiseId> {
    let mut interior_agents = BTreeSet::new();
    for a in graph.agents() {
        if graph.is_strict_ancestor(superagent, a) {
            interior_agents.insert(a.clone());
        }
    }

    let mut interior_promises = BTreeSet::new();
    let mut surface_promises = BTreeSet::new();
    for p in graph.promises() {
        if p.promiser() == superagent {
            surface_promises.insert(p.id());
        } else if interior_agents.contains(p.promiser()) {
            interior_promises.insert(p.id());
        }
    }

    CoarseGrainingDirectory {
        superagent: superagent.clone(),
        is_opaque: graph.opaque_agents().contains(superagent),
        interior_agents,
        interior_promises,
        surface_promises,
    }
}
