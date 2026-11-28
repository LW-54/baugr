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
//! #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
//! struct P { promiser: &'static str, polarity: Polarity, target: BTreeSet<&'static str>, scope: BTreeSet<&'static str>, tag: &'static str }
//!
//! impl Promise for P {
//!     type Agent = &'static str;
//!     type Body = &'static str;
//!     type Assessment = bool;
//!     fn promiser(&self) -> &&'static str { &self.promiser }
//!     fn polarity(&self) -> Polarity { self.polarity }
//!     fn target(&self) -> &BTreeSet<&'static str> { &self.target }
//!     fn scope(&self) -> &BTreeSet<&'static str> { &self.scope }
//!     fn observes(&self, other: &Self) -> bool { self.tag == "p2" && other.tag == "p1" }
//!     fn eval(&self, obs: &[(&Self, Option<&&'static str>, bool)]) -> Option<&'static str> {
//!         (self.tag == "p1" || obs.iter().any(|(_, b, ok)| b.is_some() && *ok)).then_some(self.tag)
//!     }
//! }
//!
//! let mut g = PromiseGraph::new();
//! let p1 = P { promiser: "a", polarity: Polarity::Plus, target: BTreeSet::from(["b"]), scope: BTreeSet::from(["b"]), tag: "p1" };
//! let p2 = P { promiser: "b", polarity: Polarity::Plus, target: BTreeSet::from(["c"]), scope: BTreeSet::from(["c"]), tag: "p2" };
//! g.add_promise(p1.clone());
//! g.add_promise(p2.clone());
//!
//! let sst = project_sst(&g);
//! assert!(sst.reverse_causal_cone(&SstNode::Promise(p2)).contains(&SstNode::Promise(p1)));
//! ```

use alloc::collections::BTreeSet;

use crate::promise::{Promise, PromiseGraph};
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
pub fn project_sst<P: Promise>(graph: &PromiseGraph<P>) -> SstGraph<SstNode<P::Agent, P>> {
    let mut sst = SstGraph::new();

    for a in graph.agents() {
        let _ = sst.add_node(SstNode::Agent(a.clone()), NodeKind::Thing);
    }
    for p in graph.promises() {
        let _ = sst.add_node(SstNode::Promise(p.clone()), NodeKind::Event);
        let _ = sst.add_node(SstNode::Intent(p.clone()), NodeKind::Concept);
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
            SstNode::Promise(p.clone()),
            LinkKind::Contains,
            SstNode::Agent(p.promiser().clone()),
        );
        let _ = sst.add_edge(
            SstNode::Agent(p.promiser().clone()),
            LinkKind::Expresses,
            SstNode::Intent(p.clone()),
        );
        let _ = sst.add_edge(
            SstNode::Promise(p.clone()),
            LinkKind::Expresses,
            SstNode::Intent(p.clone()),
        );

        for dep in graph.deps_of(p) {
            let _ = sst.add_edge(
                SstNode::Promise(dep.clone()),
                LinkKind::LeadsTo,
                SstNode::Promise(p.clone()),
            );
        }
    }

    sst
}

/// Extracts the [`CoarseGrainingDirectory`] of `superagent`.
#[must_use]
pub fn directory_of<P: Promise>(
    graph: &PromiseGraph<P>,
    superagent: &P::Agent,
) -> CoarseGrainingDirectory<P::Agent, P> {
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
            surface_promises.insert(p.clone());
        } else if interior_agents.contains(p.promiser()) {
            interior_promises.insert(p.clone());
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
