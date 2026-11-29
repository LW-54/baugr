//! Canonical functor `Φ : PromiseGraph -> γ(3,4)` and Superagent
//! Coarse-Graining Directories — Public Interface.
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

use alloc::collections::BTreeSet;

use crate::backend::projection as backend_proj;
use crate::promise::{PromiseGraph, PromiseId};
use crate::spacetime::SstGraph;

/// Typed node in the canonical γ(3,4) projection of a [`PromiseGraph`]:
/// - [`SstNode::Agent`] maps to [`crate::spacetime::NodeKind::Thing`] (`t`)
/// - [`SstNode::Promise`] maps to [`crate::spacetime::NodeKind::Event`] (`e`)
/// - [`SstNode::Intent`] maps to [`crate::spacetime::NodeKind::Concept`] (`c`)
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
#[inline]
#[must_use]
pub fn project_sst<A: Ord + Clone, V>(
    graph: &PromiseGraph<A, V>,
) -> SstGraph<SstNode<A, PromiseId>> {
    SstGraph(backend_proj::project_sst(&graph.0))
}

/// Extracts the [`CoarseGrainingDirectory`] of `superagent`.
#[inline]
#[must_use]
pub fn directory_of<A: Ord + Clone, V>(
    graph: &PromiseGraph<A, V>,
    superagent: &A,
) -> CoarseGrainingDirectory<A, PromiseId> {
    backend_proj::directory_of(&graph.0, superagent)
}
