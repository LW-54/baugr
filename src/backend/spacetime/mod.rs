//! Semantic Spacetime γ(3,4) backend superagent (`SstGraphCore<N>`).

mod reachability;

use alloc::collections::{BTreeMap, BTreeSet};
use core::borrow::Borrow;
use core::fmt;

use crate::backend::cache::PlanCache;
use crate::spacetime::{CoarseGrainError, LinkKind, NodeKind, SstEdge, SstError};
use reachability::{CausalCsr, bfs_general_axis};

/// Internal backing of [`crate::spacetime::SstGraph<N>`].
pub struct SstGraphCore<N> {
    nodes: BTreeMap<N, NodeKind>,
    edges: BTreeSet<SstEdge<N>>,
    present_links: u8,
    causal_cache: PlanCache<CausalCsr<N>>,
}

impl<N: Clone> Clone for SstGraphCore<N> {
    fn clone(&self) -> Self {
        Self {
            nodes: self.nodes.clone(),
            edges: self.edges.clone(),
            present_links: self.present_links,
            causal_cache: self.causal_cache.clone(),
        }
    }
}

impl<N: fmt::Debug> fmt::Debug for SstGraphCore<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SstGraph")
            .field("nodes", &self.nodes)
            .field("edges", &self.edges)
            .finish_non_exhaustive()
    }
}

impl<N: PartialEq> PartialEq for SstGraphCore<N> {
    fn eq(&self, other: &Self) -> bool {
        self.nodes == other.nodes && self.edges == other.edges
    }
}

impl<N: Eq> Eq for SstGraphCore<N> {}

impl<N: Ord + Clone> Default for SstGraphCore<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<N: Ord + Clone> SstGraphCore<N> {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            nodes: BTreeMap::new(),
            edges: BTreeSet::new(),
            present_links: 0,
            causal_cache: PlanCache::new(),
        }
    }

    #[inline]
    pub(in crate::backend) const fn from_parts_unchecked(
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

    pub(crate) fn add_node(&mut self, id: N, kind: NodeKind) -> Result<(), SstError<N>> {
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

    #[must_use]
    pub(crate) const fn nodes(&self) -> &BTreeMap<N, NodeKind> {
        &self.nodes
    }

    #[must_use]
    pub(crate) const fn edges(&self) -> &BTreeSet<SstEdge<N>> {
        &self.edges
    }

    #[must_use]
    pub(crate) fn kind_of<Q: ?Sized + Ord>(&self, id: &Q) -> Option<NodeKind>
    where
        N: Borrow<Q>,
    {
        self.nodes.get(id).copied()
    }

    pub(crate) fn add_edge(&mut self, src: N, kind: LinkKind, dst: N) -> Result<(), SstError<N>> {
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

    #[must_use]
    pub(crate) fn axis_edges(&self, axis: LinkKind) -> BTreeSet<(&N, &N)> {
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

    #[must_use]
    pub(crate) fn forward_causal_cone<Q: ?Sized + Ord>(&self, origin: &Q) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.reachable_along(origin, LinkKind::LeadsTo, false)
    }

    #[must_use]
    pub(crate) fn reverse_causal_cone<Q: ?Sized + Ord>(&self, target: &Q) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        self.reachable_along(target, LinkKind::LeadsTo, true)
    }

    #[must_use]
    pub(crate) fn reachable_along<Q: ?Sized + Ord>(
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
        bfs_general_axis(&self.edges, start_ref, axis, inv, reverse)
    }

    #[must_use]
    pub(crate) fn sources(&self, axis: LinkKind) -> BTreeSet<N> {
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

    #[must_use]
    pub(crate) fn sinks(&self, axis: LinkKind) -> BTreeSet<N> {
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

    #[must_use]
    pub(crate) fn appointed_hubs(&self, axis: LinkKind) -> BTreeSet<N> {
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

    #[must_use]
    pub(crate) fn branching_points(&self, axis: LinkKind) -> BTreeSet<N> {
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

    pub(crate) fn coarse_grain<M, F>(
        &self,
        partition: F,
    ) -> Result<SstGraphCore<M>, CoarseGrainError<N, M>>
    where
        M: Ord + Clone,
        F: Fn(&N) -> M,
    {
        let mut quotient = SstGraphCore::new();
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
