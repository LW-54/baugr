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
//! use std::collections::BTreeSet;
//! use baugr::{Polarity, Promise, PromiseGraph, SstNode, project_sst};
//!
//! let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
//! let p1 = g.add_promise(Promise::fixed(
//!     "a",
//!     Polarity::Plus,
//!     BTreeSet::from(["b"]),
//!     BTreeSet::from(["b"]),
//!     "p1",
//! ));
//! let p2 = g.add_promise(Promise::new(
//!     "b",
//!     Polarity::Plus,
//!     BTreeSet::from(["c"]),
//!     BTreeSet::from(["c"]),
//!     move |other| other.is(&p1),
//!     |obs| obs.iter().any(|o| o.assessment && o.is_active()).then_some("p2"),
//! ));
//!
//! let sst = project_sst(&g);
//! assert!(sst.reverse_causal_cone(&SstNode::Promise(p2.id())).contains(&SstNode::Promise(p1.id())));
//! ```

use alloc::collections::BTreeSet;

use crate::promise::{PromiseGraph, PromiseId};
use crate::spacetime::{LinkKind, NodeKind, SstGraph};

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
    let mut sst = SstGraph::new();

    for a in graph.agents() {
        let _ = sst.add_node(SstNode::Agent(a.clone()), NodeKind::Thing);
    }
    for p in graph.promises() {
        let _ = sst.add_node(SstNode::Promise(p.id()), NodeKind::Event);
        let _ = sst.add_node(SstNode::Intent(p.id()), NodeKind::Concept);
    }

    for (child, par) in graph.parents() {
        let _ = sst.add_edge(
            SstNode::Agent(par.clone()),
            LinkKind::Contains,
            SstNode::Agent(child.clone()),
        );
    }

    for p in graph.promises() {
        let _ = sst.add_edge(
            SstNode::Promise(p.id()),
            LinkKind::Contains,
            SstNode::Agent(p.promiser().clone()),
        );
        let _ = sst.add_edge(
            SstNode::Agent(p.promiser().clone()),
            LinkKind::Expresses,
            SstNode::Intent(p.id()),
        );
        let _ = sst.add_edge(
            SstNode::Promise(p.id()),
            LinkKind::Expresses,
            SstNode::Intent(p.id()),
        );

        for dep in graph.dependencies_of(p.id()) {
            let _ = sst.add_edge(
                SstNode::Promise(dep),
                LinkKind::LeadsTo,
                SstNode::Promise(p.id()),
            );
        }
    }

    sst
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
