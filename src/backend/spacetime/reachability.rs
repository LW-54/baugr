//! Adaptive reachability engine for Semantic Spacetime γ(3,4) graphs:
//! - Tier 0: `present_links` bitmask short-circuit (singleton in O(1))
//! - Tier 1: Causal (`LeadsTo` / `Follows`) via lazy dense `CausalCsr` over `NodeKind::Event`
//! - Tier 2: General non-causal axes via flat sorted edge-list BFS

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;

use crate::backend::repr::csr::Csr;
use crate::backend::repr::search::{to_u32, to_usize};
use crate::spacetime::{LinkKind, NodeKind, SstEdge};

/// Cached dense CSR index over `NodeKind::Event` nodes for $O(|V_{\text{cone}}| + |E_{\text{cone}}|)$
/// zero-`BTreeMap` forward and reverse causal light-cone queries.
pub(super) struct CausalCsr<N> {
    events: Vec<N>,
    fwd: Csr,
    rev: Csr,
}

impl<N: Ord + Clone> CausalCsr<N> {
    pub(super) fn build(nodes: &BTreeMap<N, NodeKind>, edges: &BTreeSet<SstEdge<N>>) -> Self {
        let events: Vec<N> = nodes
            .iter()
            .filter(|(_, k)| **k == NodeKind::Event)
            .map(|(n, _)| n.clone())
            .collect();
        let n = events.len();
        if n == 0 {
            return Self {
                events,
                fwd: Csr::empty(),
                rev: Csr::empty(),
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

        Self {
            events,
            fwd: Csr::from_pairs(n, &fwd_pairs),
            rev: Csr::from_pairs(n, &rev_pairs),
        }
    }

    pub(super) fn bfs<Q: ?Sized + Ord>(&self, start: &Q, reverse: bool) -> BTreeSet<N>
    where
        N: Borrow<Q>,
    {
        let Ok(start_idx) = self.events.binary_search_by(|n| n.borrow().cmp(start)) else {
            return BTreeSet::new();
        };
        let adj = if reverse { &self.rev } else { &self.fwd };
        if adj.is_empty_offsets() {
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
            for &v in adj.slice(u) {
                let v_i = to_usize(v);
                if let Some(seen) = visited.get_mut(v_i)
                    && !*seen
                {
                    *seen = true;
                    queue.push(v);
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

/// Flat sorted-edge BFS for non-causal axes (`Near`, `Contains`, `Expresses`, etc.).
pub(super) fn bfs_general_axis<N: Ord + Clone>(
    edges: &BTreeSet<SstEdge<N>>,
    start_ref: &N,
    axis: LinkKind,
    inv: LinkKind,
    reverse: bool,
) -> BTreeSet<N> {
    let mut pairs: Vec<(&N, &N)> = Vec::new();
    for e in edges {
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
