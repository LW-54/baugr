//! Canonical functor `Φ : PromiseGraph -> γ(3,4)` and Superagent
//! Coarse-Graining Directories.
//!
//! Derived directly from `arXiv:2506.07756v2` Appendix A (*"Only events can lead to events"*)
//! and `arXiv:1505.01716v1` §3.5–3.7 (`Coarse-graining directory`, Def. L1736).
//!
//! Mirrored 1:1 by `lean/Baugr/Projection.lean` (verified by `projectSst_wellFormed`).
//!
//! # Example
//! ```
//! use baugr::{Polarity, Promise, PromiseGraph, SstNode, project_sst};
//!
//! let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
//! let p1 = g.add_promise(Promise::fixed("a", Polarity::Plus, ["b"], "p1"));
//! let p2 = g.add_promise(Promise::new(
//!     "b",
//!     Polarity::Minus,
//!     ["a"],
//!     move |other| other.is(p1),
//!     |obs| obs.iter().any(|o| o.assessment && o.is_active()).then_some("p2"),
//! ));
//!
//! let sst = project_sst(&g);
//! assert!(sst.reverse_causal_cone(&SstNode::Promise(p2.id())).contains(&SstNode::Promise(p1.id())));
//! ```

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::promise::{PromiseGraph, PromiseId};
use crate::spacetime::{LinkKind, NodeKind, SstEdge, SstGraph};

/// Typed node in the canonical γ(3,4) projection of a [`PromiseGraph`]:
/// - [`SstNode::Agent`] maps to [`NodeKind::Thing`] (`t`)
/// - [`SstNode::Promise`] maps to [`NodeKind::Event`] (`e`)
/// - [`SstNode::Intent`] maps to [`NodeKind::Concept`] (`c`)
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SstNode<A, P> {
    /// Autonomous agent or superagent (`Thing`).
    Agent(A),
    /// Promise realization event (`Event`).
    Promise(P),
    /// Unrealized promise intent concept (`Concept`).
    Intent(P),
}

/// Coarse-graining directory for a superagent `S` (`arXiv:1505.01716v1` Def. L1736).
///
/// Captures the fine-grained interior structure hidden behind a superagent boundary
/// so transparency can be inspected on demand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoarseGrainingDirectory<A, P> {
    /// The superagent whose boundary this directory describes.
    pub superagent: A,
    /// Whether this superagent's boundary is opaque (hard non-piercing wall).
    pub is_opaque: bool,
    /// Strict descendant sub-agents contained inside `superagent`.
    pub interior_agents: BTreeSet<A>,
    /// Promises made by strict sub-agents inside `superagent`.
    pub interior_promises: BTreeSet<P>,
    /// Promises made directly on `superagent`'s own surface.
    pub surface_promises: BTreeSet<P>,
}

/// Canonical functor `Φ : PromiseGraph -> γ(3,4)`.
///
/// Emits strictly well-formed γ(3,4) edges:
/// - `Agent(superagent) --(+Contains)--> Agent(child)` (`t +C t`)
/// - `Promise(p) --(+Contains)--> Agent(promiser)` (`e +C t`)
/// - `Agent(promiser) --(+Expresses)--> Intent(p)` (`t +E c`)
/// - `Promise(p) --(+Expresses)--> Intent(p)` (`e +E c`)
/// - `Promise(dep) --(+LeadsTo)--> Promise(p)` (`e +L e`)
#[must_use]
pub fn project_sst<A: Ord + Clone, V>(
    graph: &PromiseGraph<A, V>,
) -> SstGraph<SstNode<A, PromiseId>> {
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
    SstGraph::from_parts_unchecked(nodes, edges, present_links)
}

/// Extracts the [`CoarseGrainingDirectory`] of `superagent`.
#[must_use]
pub fn directory_of<A: Ord + Clone, V>(
    graph: &PromiseGraph<A, V>,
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
