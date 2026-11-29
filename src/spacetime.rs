//! Strict Semantic Spacetime γ(3,4) typed graph algebra.
//!
//! Derived directly from Mark Burgess (2025, `arXiv:2506.07756v2` §§3–5) and
//! Mark Burgess (2015, `arXiv:1505.01716v1` §3.5).
//!
//! Every node has one of three meta-types ([`NodeKind`]):
//! - [`NodeKind::Event`] (`e`): ephemeral, realized, timelike process agent
//! - [`NodeKind::Thing`] (`t`): invariant, realized, spacelike persistent agent
//! - [`NodeKind::Concept`] (`c`): persistent, unrealized, virtual attribute / intent
//!
//! Every edge carries one of four signed link meta-types ([`LinkKind`]):
//! - `0` [`LinkKind::Near`] (`N`): symmetric proximity / similarity
//! - `±1` [`LinkKind::LeadsTo`] / [`LinkKind::Follows`] (`±L`): causal / temporal order
//! - `±2` [`LinkKind::Contains`] / [`LinkKind::ContainedBy`] (`±C`): spatial containment
//! - `±3` [`LinkKind::Expresses`] / [`LinkKind::ExpressedBy`] (`±E`): attribute / promise expression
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
use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::fmt;

use crate::cache::PlanCache;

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

    /// Returns `true` if a node of meta-type `kind` can legally participate as either
    /// source or destination on `axis` under strict γ(3,4) rules.
    #[must_use]
    pub const fn allows_node(kind: NodeKind, axis: Self) -> bool {
        Self::allowed(kind, axis, NodeKind::Event)
            || Self::allowed(kind, axis, NodeKind::Thing)
            || Self::allowed(kind, axis, NodeKind::Concept)
            || Self::allowed(NodeKind::Event, axis, kind)
            || Self::allowed(NodeKind::Thing, axis, kind)
            || Self::allowed(NodeKind::Concept, axis, kind)
    }
}

/// A directed typed edge in a Semantic Spacetime γ(3,4) graph.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SstEdge<N> {
    /// Source node identifier.
    pub src: N,
    /// Signed γ(3,4) link meta-type.
    pub kind: LinkKind,
    /// Destination node identifier.
    pub dst: N,
}

/// Errors produced when mutating an [`SstGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SstError<N> {
    /// Re-registering an existing node with an incompatible [`NodeKind`].
    KindConflict {
        /// Conflicting node identifier.
        node: N,
        /// Existing meta-type already registered.
        existing: NodeKind,
        /// Attempted conflicting meta-type.
        attempted: NodeKind,
    },
    /// Either source or destination node has not been registered in the graph.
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

#[inline]
fn to_usize(x: u32) -> usize {
    usize::try_from(x).unwrap_or(0)
}

#[inline]
fn to_u32(x: usize) -> u32 {
    u32::try_from(x).unwrap_or(u32::MAX)
}

fn build_csr(num_buckets: usize, pairs: &[(u32, u32)]) -> (Vec<usize>, Vec<u32>) {
    if num_buckets == 0 || pairs.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut offsets = vec![0usize; num_buckets.saturating_add(1)];
    for &(b, _) in pairs {
        if let Some(slot) = offsets.get_mut(to_usize(b).saturating_add(1)) {
            *slot = slot.saturating_add(1);
        }
    }
    let mut running = 0usize;
    for slot in &mut offsets {
        running = running.saturating_add(*slot);
        *slot = running;
    }
    let mut data = vec![0u32; pairs.len()];
    for &(b, item) in pairs {
        let b_i = to_usize(b);
        if b_i < num_buckets
            && let Some(pos) = offsets.get_mut(b_i)
        {
            if let Some(dst) = data.get_mut(*pos) {
                *dst = item;
            }
            *pos = pos.saturating_add(1);
        }
    }
    offsets.rotate_right(1);
    if let Some(first) = offsets.first_mut() {
        *first = 0;
    }
    (offsets, data)
}

/// Cached dense CSR index over `NodeKind::Event` nodes for $O(|V_{\text{cone}}| + |E_{\text{cone}}|)$
/// zero-`BTreeMap` forward and reverse causal light-cone queries.
struct CausalCsr<N> {
    events: Vec<N>,
    fwd_offsets: Vec<usize>,
    fwd_data: Vec<u32>,
    rev_offsets: Vec<usize>,
    rev_data: Vec<u32>,
}

impl<N: Ord + Clone> CausalCsr<N> {
    fn build(nodes: &BTreeMap<N, NodeKind>, edges: &BTreeSet<SstEdge<N>>) -> Self {
        let events: Vec<N> = nodes
            .iter()
            .filter(|(_, k)| **k == NodeKind::Event)
            .map(|(n, _)| n.clone())
            .collect();
        let n = events.len();
        if n == 0 {
            return Self {
                events,
                fwd_offsets: Vec::new(),
                fwd_data: Vec::new(),
                rev_offsets: Vec::new(),
                rev_data: Vec::new(),
            };
        }
        let mut fwd_pairs: Vec<(u32, u32)> = Vec::new();
        let mut rev_pairs: Vec<(u32, u32)> = Vec::new();
        let mut last_src: Option<(&N, Option<u32>)> = None;

        for e in edges {
            let is_fwd = match e.kind {
                LinkKind::LeadsTo => true,
                LinkKind::Follows => false,
                _ => continue,
            };
            let src_id = match last_src {
                Some((prev, cached)) if prev == &e.src => cached,
                _ => {
                    let id = events.binary_search(&e.src).ok().map(to_u32);
                    last_src = Some((&e.src, id));
                    id
                }
            };
            let Some(u) = src_id else { continue };
            let Ok(v_idx) = events.binary_search(&e.dst) else {
                continue;
            };
            let v = to_u32(v_idx);
            if is_fwd {
                fwd_pairs.push((u, v));
                rev_pairs.push((v, u));
            } else {
                fwd_pairs.push((v, u));
                rev_pairs.push((u, v));
            }
        }

        let (fwd_offsets, fwd_data) = build_csr(n, &fwd_pairs);
        let (rev_offsets, rev_data) = build_csr(n, &rev_pairs);
        Self {
            events,
            fwd_offsets,
            fwd_data,
            rev_offsets,
            rev_data,
        }
    }

    fn bfs<Q: ?Sized + Ord>(&self, start: &Q, reverse: bool) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        let Ok(start_idx) = self.events.binary_search_by(|n| n.borrow().cmp(start)) else {
            return BTreeSet::new();
        };
        let (offsets, data) = if reverse {
            (&self.rev_offsets, &self.rev_data)
        } else {
            (&self.fwd_offsets, &self.fwd_data)
        };
        if offsets.is_empty() {
            let mut out = BTreeSet::new();
            if let Some(n) = self.events.get(start_idx) {
                out.insert(n.clone());
            }
            return out;
        }
        let mut visited = vec![false; self.events.len()];
        let mut queue: Vec<u32> = Vec::new();
        if let Some(slot) = visited.get_mut(start_idx) {
            *slot = true;
        }
        queue.push(to_u32(start_idx));
        let mut head = 0usize;

        while let Some(&u) = queue.get(head) {
            head = head.saturating_add(1);
            let u_i = to_usize(u);
            let (Some(&s), Some(&e)) = (offsets.get(u_i), offsets.get(u_i.saturating_add(1)))
            else {
                continue;
            };
            if let Some(neighbors) = data.get(s..e) {
                for &v in neighbors {
                    let v_i = to_usize(v);
                    if let Some(seen) = visited.get_mut(v_i)
                        && !*seen
                    {
                        *seen = true;
                        queue.push(v);
                    }
                }
            }
        }

        if queue.len() > 1 {
            queue.sort_unstable();
        }
        queue
            .into_iter()
            .filter_map(|i| self.events.get(to_usize(i)).cloned())
            .collect()
    }
}

/// A well-formed typed Semantic Spacetime γ(3,4) graph.
///
/// Both [`SstGraph::add_node`] (rejecting conflicting re-typing) and
/// [`SstGraph::add_edge`] (enforcing [`LinkKind::allowed`]) maintain γ(3,4)
/// well-formedness as an unbreakable structural invariant.
pub struct SstGraph<N> {
    nodes: BTreeMap<N, NodeKind>,
    edges: BTreeSet<SstEdge<N>>,
    present_links: u8,
    causal_cache: PlanCache<CausalCsr<N>>,
}

impl<N: Clone> Clone for SstGraph<N> {
    fn clone(&self) -> Self {
        Self {
            nodes: self.nodes.clone(),
            edges: self.edges.clone(),
            present_links: self.present_links,
            causal_cache: self.causal_cache.clone(),
        }
    }
}

impl<N: fmt::Debug> fmt::Debug for SstGraph<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SstGraph")
            .field("nodes", &self.nodes)
            .field("edges", &self.edges)
            .finish_non_exhaustive()
    }
}

impl<N: PartialEq> PartialEq for SstGraph<N> {
    fn eq(&self, other: &Self) -> bool {
        self.nodes == other.nodes && self.edges == other.edges
    }
}

impl<N: Eq> Eq for SstGraph<N> {}

impl<N: Ord + Clone> Default for SstGraph<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<N: Ord + Clone> SstGraph<N> {
    /// Creates an empty γ(3,4) Semantic Spacetime graph.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: BTreeMap::new(),
            edges: BTreeSet::new(),
            present_links: 0,
            causal_cache: PlanCache::new(),
        }
    }

    /// Constructs a pre-verified [`SstGraph`] directly from bulk-built collections.
    #[inline]
    pub(crate) const fn from_parts_unchecked(
        nodes: BTreeMap<N, NodeKind>,
        edges: BTreeSet<SstEdge<N>>,
        present_links: u8,
    ) -> Self {
        Self {
            nodes,
            edges,
            present_links,
            causal_cache: PlanCache::new(),
        }
    }

    /// Registers a node with its γ(3,4) meta-type (idempotent if the kind matches).
    ///
    /// # Errors
    /// Returns [`SstError::KindConflict`] if `id` is already registered with a different [`NodeKind`].
    pub fn add_node(&mut self, id: N, kind: NodeKind) -> Result<(), SstError<N>> {
        match self.nodes.entry(id) {
            alloc::collections::btree_map::Entry::Occupied(occ) => {
                let existing = *occ.get();
                if existing != kind {
                    return Err(SstError::KindConflict {
                        node: occ.key().clone(),
                        existing,
                        attempted: kind,
                    });
                }
            }
            alloc::collections::btree_map::Entry::Vacant(vac) => {
                if kind == NodeKind::Event {
                    self.causal_cache.clear();
                }
                vac.insert(kind);
            }
        }
        Ok(())
    }

    /// Returns the map of registered nodes and their meta-types.
    #[must_use]
    pub const fn nodes(&self) -> &BTreeMap<N, NodeKind> {
        &self.nodes
    }

    /// Returns the set of raw stored well-formed edges.
    #[must_use]
    pub const fn edges(&self) -> &BTreeSet<SstEdge<N>> {
        &self.edges
    }

    /// Looks up the [`NodeKind`] of `id`, if present.
    #[must_use]
    pub fn kind_of<Q: ?Sized + Ord>(&self, id: &Q) -> Option<NodeKind>
    where
        N: Borrow<Q>,
    {
        self.nodes.get(id).copied()
    }

    /// Inserts a typed edge after checking node existence and strict γ(3,4) admissibility.
    ///
    /// # Errors
    /// Returns [`SstError::UnknownNode`] if `src` or `dst` is not registered, or
    /// [`SstError::DisallowedTransition`] if `(kind(src), link, kind(dst))` violates
    /// [`LinkKind::allowed`].
    pub fn add_edge(&mut self, src: N, kind: LinkKind, dst: N) -> Result<(), SstError<N>> {
        let Some(&src_kind) = self.nodes.get(&src) else {
            return Err(SstError::UnknownNode(src));
        };
        let Some(&dst_kind) = self.nodes.get(&dst) else {
            return Err(SstError::UnknownNode(dst));
        };
        if !LinkKind::allowed(src_kind, kind, dst_kind) {
            return Err(SstError::DisallowedTransition {
                src,
                src_kind,
                link: kind,
                dst,
                dst_kind,
            });
        }
        if matches!(kind, LinkKind::LeadsTo | LinkKind::Follows) {
            self.causal_cache.clear();
        }
        self.present_links |= kind.bit();
        self.edges.insert(SstEdge { src, kind, dst });
        Ok(())
    }

    /// Deduplicated directed adjacency pairs along `axis`, automatically normalizing
    /// dual inverse links (`u --r⁻¹--> v` contributes `(v, u)` to `r`, and `Near` is
    /// symmetric) (`arXiv:2506.07756v2` §§3.1 & 5.2).
    #[must_use]
    pub fn axis_edges(&self, axis: LinkKind) -> BTreeSet<(&N, &N)> {
        let inv = axis.inv();
        let mut out = BTreeSet::new();
        for e in &self.edges {
            if e.kind == axis {
                out.insert((&e.src, &e.dst));
            }
            if e.kind == inv {
                out.insert((&e.dst, &e.src));
            }
        }
        out
    }

    /// Forward causal light cone `J⁺(origin)` along [`LinkKind::LeadsTo`] (and dual [`LinkKind::Follows`]).
    #[must_use]
    pub fn forward_causal_cone<Q: ?Sized + Ord>(&self, origin: &Q) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.reachable_along(origin, LinkKind::LeadsTo, false)
    }

    /// Reverse causal light cone `J⁻(target)` along [`LinkKind::LeadsTo`] backwards (and dual [`LinkKind::Follows`]).
    #[must_use]
    pub fn reverse_causal_cone<Q: ?Sized + Ord>(&self, target: &Q) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.reachable_along(target, LinkKind::LeadsTo, true)
    }

    /// Computes reflexive reachability from `start` along `axis` in `O(V + E)` time,
    /// honoring dual inverse links. Returns an empty set if `start` is not registered.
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
        let Some((start_ref, &start_kind)) = self.nodes.get_key_value(start) else {
            return BTreeSet::new();
        };
        let inv = axis.inv();
        if !LinkKind::allows_node(start_kind, axis)
            || (self.present_links & (axis.bit() | inv.bit())) == 0
        {
            let mut out = BTreeSet::new();
            out.insert(start_ref.clone());
            return out;
        }
        // Causal fast path (`LeadsTo` / `Follows`): automatic lazy dense CSR over `Event` nodes.
        if matches!(axis, LinkKind::LeadsTo | LinkKind::Follows) {
            let eff_reverse = if axis == LinkKind::Follows {
                !reverse
            } else {
                reverse
            };
            return self.causal_cache.with_plan(
                || CausalCsr::build(&self.nodes, &self.edges),
                |csr| csr.bfs(start, eff_reverse),
            );
        }

        // General axis fast path: single flat sorted edge list instead of `BTreeMap<&N, Vec<&N>>`.
        let mut pairs: Vec<(&N, &N)> = Vec::new();
        for e in &self.edges {
            if e.kind == axis {
                if reverse {
                    pairs.push((&e.dst, &e.src));
                } else {
                    pairs.push((&e.src, &e.dst));
                }
            }
            if e.kind == inv {
                if reverse {
                    pairs.push((&e.src, &e.dst));
                } else {
                    pairs.push((&e.dst, &e.src));
                }
            }
        }
        pairs.sort_unstable_by_key(|&(u, _)| u);

        let mut visited: BTreeSet<&N> = BTreeSet::new();
        let mut queue: Vec<&N> = Vec::new();
        visited.insert(start_ref);
        queue.push(start_ref);
        let mut head = 0usize;

        while let Some(&cur) = queue.get(head) {
            head = head.saturating_add(1);
            let pos = pairs.partition_point(|&(u, _)| u < cur);
            if let Some(tail) = pairs.get(pos..) {
                for &(u, next) in tail {
                    if u != cur {
                        break;
                    }
                    if visited.insert(next) {
                        queue.push(next);
                    }
                }
            }
        }
        visited.into_iter().cloned().collect()
    }

    /// Source nodes on a directed axis (in-degree `0` among nodes whose [`NodeKind`] can
    /// legally participate in `axis`, `arXiv:2506.07756v2` §4.2 & §5.3).
    #[must_use]
    pub fn sources(&self, axis: LinkKind) -> BTreeSet<N> {
        let has_in: BTreeSet<&N> = self
            .axis_edges(axis)
            .into_iter()
            .map(|(_, dst)| dst)
            .collect();
        self.nodes
            .iter()
            .filter(|(n, k)| LinkKind::allows_node(**k, axis) && !has_in.contains(n))
            .map(|(n, _)| n.clone())
            .collect()
    }

    /// Absorbing sink nodes on a directed axis (out-degree `0` among nodes whose [`NodeKind`]
    /// can legally participate in `axis`, `arXiv:2506.07756v2` §4.2 & §5.3).
    #[must_use]
    pub fn sinks(&self, axis: LinkKind) -> BTreeSet<N> {
        let has_out: BTreeSet<&N> = self
            .axis_edges(axis)
            .into_iter()
            .map(|(src, _)| src)
            .collect();
        self.nodes
            .iter()
            .filter(|(n, k)| LinkKind::allows_node(**k, axis) && !has_out.contains(n))
            .map(|(n, _)| n.clone())
            .collect()
    }

    /// Appointed hub nodes on a directed axis (in-degree `>= 2`, `arXiv:2506.07756v2` §4.2).
    #[must_use]
    pub fn appointed_hubs(&self, axis: LinkKind) -> BTreeSet<N> {
        let mut in_deg: BTreeMap<&N, usize> = BTreeMap::new();
        for (_, dst) in self.axis_edges(axis) {
            let entry = in_deg.entry(dst).or_insert(0);
            *entry = entry.saturating_add(1);
        }
        in_deg
            .into_iter()
            .filter(|(_, d)| *d >= 2)
            .map(|(n, _)| n.clone())
            .collect()
    }

    /// Branching nodes on a directed axis (out-degree `>= 2`, `arXiv:2506.07756v2` §5.3).
    #[must_use]
    pub fn branching_points(&self, axis: LinkKind) -> BTreeSet<N> {
        let mut out_deg: BTreeMap<&N, usize> = BTreeMap::new();
        for (src, _) in self.axis_edges(axis) {
            let entry = out_deg.entry(src).or_insert(0);
            *entry = entry.saturating_add(1);
        }
        out_deg
            .into_iter()
            .filter(|(_, d)| *d >= 2)
            .map(|(n, _)| n.clone())
            .collect()
    }

    /// Quotient coarse-graining functor `G` (`arXiv:1505.01716v1` §3.5,
    /// `arXiv:2506.07756v2` §4.4, verified by Lean 4 `coarseGrain_wellFormed`).
    ///
    /// Maps every node `n` to supernode `partition(n)`, drops interior self-loops
    /// (`partition(src) == partition(dst)`), and preserves all exterior edges.
    ///
    /// # Errors
    /// Returns [`CoarseGrainError`] if `partition` maps two nodes of different
    /// [`NodeKind`] to the same supernode (violating kind-homogeneity).
    pub fn coarse_grain<M, F>(&self, partition: F) -> Result<SstGraph<M>, CoarseGrainError<N, M>>
    where
        M: Ord + Clone,
        F: Fn(&N) -> M,
    {
        let mut quotient = SstGraph::new();
        for (n, &kind) in &self.nodes {
            let grain = partition(n);
            if let Some(&existing_kind) = quotient.nodes.get(&grain) {
                if existing_kind != kind {
                    return Err(CoarseGrainError {
                        grain,
                        existing_kind,
                        conflicting_node: n.clone(),
                        conflicting_kind: kind,
                    });
                }
            } else {
                quotient.nodes.insert(grain, kind);
            }
        }

        for e in &self.edges {
            let src = partition(&e.src);
            let dst = partition(&e.dst);
            if src != dst {
                quotient.present_links |= e.kind.bit();
                quotient.edges.insert(SstEdge {
                    src,
                    kind: e.kind,
                    dst,
                });
            }
        }
        Ok(quotient)
    }
}
