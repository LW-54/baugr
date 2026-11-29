//! Strict Semantic Spacetime γ(3,4) typed graph algebra — Public Interface.
//!
//! Defines the pure γ(3,4) ontology (`NodeKind`, `LinkKind`, `SstEdge`, errors) and
//! a thin opaque facade [`SstGraph<N>`] (`#[repr(transparent)]`) backed by the
//! private fractal implementation in `crate::backend::spacetime`.
//!
//! Derived directly from Mark Burgess (2025, `arXiv:2506.07756v2` §§3–5) and
//! Mark Burgess (2015, `arXiv:1505.01716v1` §3.5).
//!
//! # Example
//! ```
//! use baugr::{LinkKind, NodeKind, SstGraph};
//!
//! let mut g = SstGraph::new();
//! g.add_node("flight", NodeKind::Event).unwrap();
//! g.add_node("landing", NodeKind::Event).unwrap();
//! g.add_node("butterfly", NodeKind::Thing).unwrap();
//! g.add_node("blue", NodeKind::Concept).unwrap();
//!
//! // Inverse links normalize automatically (`landing -L flight` == `flight +L landing`).
//! g.add_edge("landing", LinkKind::Follows, "flight").unwrap();
//! assert!(g.forward_causal_cone(&"flight").contains("landing"));
//!
//! // Disallowed transitions (`Thing +L Event`) are rejected structurally.
//! assert!(g.add_edge("butterfly", LinkKind::LeadsTo, "flight").is_err());
//! ```

use alloc::collections::{BTreeMap, BTreeSet};
use core::borrow::Borrow;
use core::fmt;

use crate::backend::spacetime::SstGraphCore;

/// The 3 node meta-types of Semantic Spacetime γ(3,4) (`arXiv:2506.07756v2` §3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NodeKind {
    /// `e` — Event: ephemeral, realized, timelike process agent.
    Event,
    /// `t` — Thing: invariant, realized, spacelike persistent agent.
    Thing,
    /// `c` — Concept: persistent, unrealized, virtual attribute, property, or intent.
    Concept,
}

/// The 4 signed link meta-types of Semantic Spacetime γ(3,4) (`arXiv:2506.07756v2` Table 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinkKind {
    /// `0` (`N`): symmetric proximity or similarity.
    Near,
    /// `+1` (`+L`): causal or temporal precedence (`enables`, `causes`, `precedes`).
    LeadsTo,
    /// `-1` (`-L`): causal or temporal dependence (`depends on`, `follows`).
    Follows,
    /// `+2` (`+C`): spatial containment or membership (`contains`, `surrounds`).
    Contains,
    /// `-2` (`-C`): interiority or participation (`is part of`, `inside`).
    ContainedBy,
    /// `+3` (`+E`): qualitative property or promise expression (`expresses`, `promises`).
    Expresses,
    /// `-3` (`-E`): converse expression (`is expressed by`, `is property of`).
    ExpressedBy,
}

impl LinkKind {
    /// Returns the exact algebraic inverse `r⁻¹` satisfying `(r⁻¹)⁻¹ = r`.
    #[inline]
    #[must_use]
    pub const fn inv(self) -> Self {
        match self {
            Self::Near => Self::Near,
            Self::LeadsTo => Self::Follows,
            Self::Follows => Self::LeadsTo,
            Self::Contains => Self::ContainedBy,
            Self::ContainedBy => Self::Contains,
            Self::Expresses => Self::ExpressedBy,
            Self::ExpressedBy => Self::Expresses,
        }
    }

    /// Evaluates the strict γ(3,4) transition predicate (`arXiv:2506.07756v2` Rules 1–2,
    /// L614–624 & L1234–1245; ratified in `ADR-0018` A2):
    ///
    /// - `Near`: strictly homogeneous (`e-e`, `t-t`, `c-c`).
    /// - `LeadsTo`: strictly `Event -> Event`.
    /// - `Contains`: realized non-ascending (`e->e`, `e->t`, `t->t`).
    /// - `Expresses`: target is strictly `Concept` (`e->c`, `t->c`, `c->c`).
    /// - Negative links: exact antisymmetric converse of their positive duals.
    #[inline]
    #[must_use]
    pub const fn allowed(src: NodeKind, link: Self, dst: NodeKind) -> bool {
        match link {
            Self::Near => matches!(
                (src, dst),
                (NodeKind::Event, NodeKind::Event)
                    | (NodeKind::Thing, NodeKind::Thing)
                    | (NodeKind::Concept, NodeKind::Concept)
            ),
            Self::LeadsTo | Self::Follows => {
                matches!((src, dst), (NodeKind::Event, NodeKind::Event))
            }
            Self::Contains => matches!(
                (src, dst),
                (NodeKind::Event, NodeKind::Event | NodeKind::Thing)
                    | (NodeKind::Thing, NodeKind::Thing)
            ),
            Self::ContainedBy => matches!(
                (dst, src),
                (NodeKind::Event, NodeKind::Event | NodeKind::Thing)
                    | (NodeKind::Thing, NodeKind::Thing)
            ),
            Self::Expresses => matches!(dst, NodeKind::Concept),
            Self::ExpressedBy => matches!(src, NodeKind::Concept),
        }
    }

    #[inline]
    pub(crate) const fn bit(self) -> u8 {
        match self {
            Self::Near => 1 << 0,
            Self::LeadsTo => 1 << 1,
            Self::Follows => 1 << 2,
            Self::Contains => 1 << 3,
            Self::ContainedBy => 1 << 4,
            Self::Expresses => 1 << 5,
            Self::ExpressedBy => 1 << 6,
        }
    }

    /// Returns `true` if a node of kind `k` can legally participate as an endpoint
    /// (source or target) on `axis`.
    #[inline]
    #[must_use]
    pub const fn allows_node(k: NodeKind, axis: Self) -> bool {
        match axis {
            Self::Near | Self::Expresses | Self::ExpressedBy => true,
            Self::LeadsTo | Self::Follows => matches!(k, NodeKind::Event),
            Self::Contains | Self::ContainedBy => matches!(k, NodeKind::Event | NodeKind::Thing),
        }
    }
}

/// Directed typed edge in a [`SstGraph`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SstEdge<N> {
    /// Source node identifier.
    pub src: N,
    /// Typed γ(3,4) link meta-type.
    pub kind: LinkKind,
    /// Destination node identifier.
    pub dst: N,
}

/// Error produced when inserting an invalid node or disallowed γ(3,4) transition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SstError<N> {
    /// Attempted to re-register an existing node with a conflicting [`NodeKind`].
    KindConflict {
        /// Conflicting node identifier.
        node: N,
        /// Existing registered meta-type.
        existing: NodeKind,
        /// Attempted conflicting meta-type.
        attempted: NodeKind,
    },
    /// Attempted to attach an edge to an unregistered node.
    UnknownNode(N),
    /// The transition `(src_kind, link, dst_kind)` violates the strict γ(3,4) rules.
    DisallowedTransition {
        /// Source node identifier.
        src: N,
        /// Source node meta-type.
        src_kind: NodeKind,
        /// Attempted link meta-type.
        link: LinkKind,
        /// Destination node identifier.
        dst: N,
        /// Destination node meta-type.
        dst_kind: NodeKind,
    },
}

impl<N: fmt::Debug> fmt::Display for SstError<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::KindConflict {
                node,
                existing,
                attempted,
            } => write!(
                f,
                "node {node:?} already registered as {existing:?}, cannot retype as {attempted:?}"
            ),
            Self::UnknownNode(n) => write!(f, "unknown SST node: {n:?}"),
            Self::DisallowedTransition {
                src,
                src_kind,
                link,
                dst,
                dst_kind,
            } => write!(
                f,
                "disallowed γ(3,4) transition: {src:?} ({src_kind:?}) --{link:?}--> {dst:?} ({dst_kind:?})"
            ),
        }
    }
}

impl<N: fmt::Debug> core::error::Error for SstError<N> {}

/// Error produced when quotient coarse-graining merges nodes of incompatible [`NodeKind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoarseGrainError<N, M> {
    /// Quotient supernode where the kind mismatch occurred.
    pub grain: M,
    /// First node's meta-type assigned to `grain`.
    pub existing_kind: NodeKind,
    /// Conflicting node mapped to the same `grain`.
    pub conflicting_node: N,
    /// Meta-type of the conflicting node.
    pub conflicting_kind: NodeKind,
}

impl<N: fmt::Debug, M: fmt::Debug> fmt::Display for CoarseGrainError<N, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "inhomogeneous coarse grain {:?}: {:?} conflicts with node {:?} ({:?})",
            self.grain, self.existing_kind, self.conflicting_node, self.conflicting_kind
        )
    }
}

impl<N: fmt::Debug, M: fmt::Debug> core::error::Error for CoarseGrainError<N, M> {}

/// A well-formed typed Semantic Spacetime γ(3,4) graph.
///
/// Both [`SstGraph::add_node`] (rejecting conflicting re-typing) and
/// [`SstGraph::add_edge`] (enforcing [`LinkKind::allowed`]) maintain γ(3,4)
/// well-formedness as an unbreakable structural invariant.
#[repr(transparent)]
pub struct SstGraph<N>(pub(crate) SstGraphCore<N>);

impl<N: Clone> Clone for SstGraph<N> {
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<N: fmt::Debug> fmt::Debug for SstGraph<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<N: PartialEq> PartialEq for SstGraph<N> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<N: Eq> Eq for SstGraph<N> {}

impl<N: Ord + Clone> Default for SstGraph<N> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<N: Ord + Clone> SstGraph<N> {
    /// Creates an empty γ(3,4) Semantic Spacetime graph.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self(SstGraphCore::new())
    }

    /// Registers a node with its γ(3,4) meta-type (idempotent if the kind matches).
    ///
    /// # Errors
    /// Returns [`SstError::KindConflict`] if `id` is already registered with a different [`NodeKind`].
    #[inline]
    pub fn add_node(&mut self, id: N, kind: NodeKind) -> Result<(), SstError<N>> {
        self.0.add_node(id, kind)
    }

    /// Returns the map of registered nodes and their meta-types.
    #[inline]
    #[must_use]
    pub const fn nodes(&self) -> &BTreeMap<N, NodeKind> {
        self.0.nodes()
    }

    /// Returns the set of raw stored well-formed edges.
    #[inline]
    #[must_use]
    pub const fn edges(&self) -> &BTreeSet<SstEdge<N>> {
        self.0.edges()
    }

    /// Looks up the [`NodeKind`] of `id`, if present.
    #[inline]
    #[must_use]
    pub fn kind_of<Q: ?Sized + Ord>(&self, id: &Q) -> Option<NodeKind>
    where
        N: Borrow<Q>,
    {
        self.0.kind_of(id)
    }

    /// Inserts a typed edge after checking node existence and strict γ(3,4) admissibility.
    ///
    /// # Errors
    /// Returns [`SstError::UnknownNode`] if `src` or `dst` is not registered, or
    /// [`SstError::DisallowedTransition`] if `(kind(src), link, kind(dst))` violates
    /// [`LinkKind::allowed`].
    #[inline]
    pub fn add_edge(&mut self, src: N, kind: LinkKind, dst: N) -> Result<(), SstError<N>> {
        self.0.add_edge(src, kind, dst)
    }

    /// Deduplicated directed adjacency pairs along `axis`, automatically normalizing
    /// dual inverse links (`arXiv:2506.07756v2` §§3.1 & 5.2).
    #[inline]
    #[must_use]
    pub fn axis_edges(&self, axis: LinkKind) -> BTreeSet<(&N, &N)> {
        self.0.axis_edges(axis)
    }

    /// Forward causal light cone `J⁺(origin)` along [`LinkKind::LeadsTo`] (and dual [`LinkKind::Follows`]).
    #[inline]
    #[must_use]
    pub fn forward_causal_cone<Q: ?Sized + Ord>(&self, origin: &Q) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.0.forward_causal_cone(origin)
    }

    /// Reverse causal light cone `J⁻(target)` along [`LinkKind::LeadsTo`] backwards (and dual [`LinkKind::Follows`]).
    #[inline]
    #[must_use]
    pub fn reverse_causal_cone<Q: ?Sized + Ord>(&self, target: &Q) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.0.reverse_causal_cone(target)
    }

    /// Computes reflexive reachability from `start` along `axis` in `O(V + E)` time,
    /// honoring dual inverse links. Returns an empty set if `start` is not registered.
    #[inline]
    #[must_use]
    pub fn reachable_along<Q: ?Sized + Ord>(
        &self,
        start: &Q,
        axis: LinkKind,
        reverse: bool,
    ) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.0.reachable_along(start, axis, reverse)
    }

    /// Source nodes on a directed axis (in-degree `0` among nodes whose [`NodeKind`] can
    /// legally participate in `axis`, `arXiv:2506.07756v2` §4.2 & §5.3).
    #[inline]
    #[must_use]
    pub fn sources(&self, axis: LinkKind) -> BTreeSet<N> {
        self.0.sources(axis)
    }

    /// Absorbing sink nodes on a directed axis (out-degree `0` among nodes whose [`NodeKind`]
    /// can legally participate in `axis`, `arXiv:2506.07756v2` §4.2 & §5.3).
    #[inline]
    #[must_use]
    pub fn sinks(&self, axis: LinkKind) -> BTreeSet<N> {
        self.0.sinks(axis)
    }

    /// Appointed hub nodes on a directed axis (in-degree `>= 2`, `arXiv:2506.07756v2` §4.2).
    #[inline]
    #[must_use]
    pub fn appointed_hubs(&self, axis: LinkKind) -> BTreeSet<N> {
        self.0.appointed_hubs(axis)
    }

    /// Branching nodes on a directed axis (out-degree `>= 2`, `arXiv:2506.07756v2` §5.3).
    #[inline]
    #[must_use]
    pub fn branching_points(&self, axis: LinkKind) -> BTreeSet<N> {
        self.0.branching_points(axis)
    }

    /// Quotient coarse-graining functor `G` (`arXiv:1505.01716v1` §3.5,
    /// `arXiv:2506.07756v2` §4.4, verified by Lean 4 `coarseGrain_wellFormed`).
    ///
    /// # Errors
    /// Returns [`CoarseGrainError`] if `partition` maps two nodes of different
    /// [`NodeKind`] to the same supernode (violating kind-homogeneity).
    #[inline]
    pub fn coarse_grain<M, F>(&self, partition: F) -> Result<SstGraph<M>, CoarseGrainError<N, M>>
    where
        M: Ord + Clone,
        F: Fn(&N) -> M,
    {
        self.0.coarse_grain(partition).map(SstGraph)
    }
}
