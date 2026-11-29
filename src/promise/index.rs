//! Dense integer-interned, CSR-backed graph index for $O(|P| \log |A| + |E|)$
//! dependency discovery, $O(1)$ Euler-tour ancestor checks, and zero-`memcmp` traversal.
//!
//! Pure internal acceleration layer preserving bit-for-bit identical semantics to the
//! Lean 4 specification (`lean/Baugr/Promise.lean`).

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use super::containment::Containment;
use super::{Behavior, ErasedPromise, Polarity};

const NONE_U32: u32 = u32::MAX;
const FLAG_IS_PLUS: u8 = 1 << 0;
const FLAG_EXPLICIT_SCOPE: u8 = 1 << 1;

#[inline]
pub(super) fn to_usize(x: u32) -> usize {
    usize::try_from(x).unwrap_or(0)
}

#[inline]
pub(super) fn to_u32(x: usize) -> u32 {
    u32::try_from(x).unwrap_or(NONE_U32)
}

/// Compact Compressed Sparse Row (CSR) adjacency list over dense `u32` IDs.
#[derive(Clone)]
pub(super) struct Csr {
    offsets: Vec<usize>,
    data: Vec<u32>,
}

impl Csr {
    pub(super) const fn empty() -> Self {
        Self {
            offsets: Vec::new(),
            data: Vec::new(),
        }
    }

    pub(super) const fn from_raw(offsets: Vec<usize>, data: Vec<u32>) -> Self {
        Self { offsets, data }
    }

    #[inline]
    pub(super) const fn data_len(&self) -> usize {
        self.data.len()
    }

    /// Builds a CSR from a slice of `(bucket_idx, item)` pairs via two-pass counting scatter.
    pub(super) fn from_pairs(num_buckets: usize, pairs: &[(u32, u32)]) -> Self {
        if num_buckets == 0 || pairs.is_empty() {
            return Self::empty();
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
        Self { offsets, data }
    }

    #[inline]
    pub(super) fn slice(&self, bucket: u32) -> &[u32] {
        let i = to_usize(bucket);
        let (Some(&start), Some(&end)) =
            (self.offsets.get(i), self.offsets.get(i.saturating_add(1)))
        else {
            return &[];
        };
        self.data.get(start..end).unwrap_or(&[])
    }

    /// Streams every bucket's slice sequentially without per-step offset indexing.
    #[inline]
    pub(super) fn iter_slices(&self) -> impl Iterator<Item = &[u32]> {
        self.offsets.windows(2).map(|w| match w {
            &[start, end] => self.data.get(start..end).unwrap_or(&[]),
            _ => &[],
        })
    }
}

#[inline]
fn slice_contains_u32(slice: &[u32], needle: u32) -> bool {
    if slice.len() <= 8 {
        slice.contains(&needle)
    } else {
        slice.binary_search(&needle).is_ok()
    }
}

/// Exponential (galloping) lookup for strictly ascending keys in sorted `agents`,
/// advancing `*lo`. Hits in 1 comparison on consecutive keys and takes $O(1 + \log d)$
/// comparisons when the index gap is $d$.
#[inline]
pub(super) fn gallop_agent<A: Ord>(agents: &[&A], lo: &mut usize, key: &A) -> Option<u32> {
    let base = *lo;
    let tail = agents.get(base..)?;
    let &first = tail.first()?;
    match first.cmp(key) {
        Ordering::Equal => {
            *lo = base.saturating_add(1);
            return Some(to_u32(base));
        }
        Ordering::Greater => return None,
        Ordering::Less => {}
    }
    let len = tail.len();
    let mut prev = 1usize;
    let mut hi = 1usize;
    while hi < len {
        match tail.get(hi).map(|&a| a.cmp(key)) {
            Some(Ordering::Equal) => {
                let found = base.saturating_add(hi);
                *lo = found.saturating_add(1);
                return Some(to_u32(found));
            }
            Some(Ordering::Greater) | None => break,
            Some(Ordering::Less) => {
                prev = hi.saturating_add(1);
                hi = hi.saturating_mul(2).saturating_add(1);
            }
        }
    }
    let end = hi.min(len);
    let sub = tail.get(prev..end)?;
    match sub.binary_search(&key) {
        Ok(rel) => {
            let found = base.saturating_add(prev).saturating_add(rel);
            *lo = found.saturating_add(1);
            Some(to_u32(found))
        }
        Err(rel) => {
            *lo = base.saturating_add(prev).saturating_add(rel);
            None
        }
    }
}

/// Interns every element of sorted `set` present in sorted `agents`, passing its dense
/// `u32` ID to `emit`. Uses direct binary search for the first element (optimal for
/// 1-element sets and distant offsets) and exponential galloping for subsequent elements.
#[inline]
fn for_each_interned<A: Ord, F>(agents: &[&A], set: &BTreeSet<A>, mut emit: F)
where
    F: FnMut(u32),
{
    let mut iter = set.iter();
    let Some(first) = iter.next() else {
        return;
    };
    let mut lo = match agents.binary_search(&first) {
        Ok(idx) => {
            emit(to_u32(idx));
            idx.saturating_add(1)
        }
        Err(idx) => idx,
    };
    for elem in iter {
        if let Some(id) = gallop_agent(agents, &mut lo, elem) {
            emit(id);
        }
    }
}

struct ContainmentTour {
    has_opaque: bool,
    has_containment: bool,
    chamber: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
}

fn build_containment_tour<A: Ord>(containment: &Containment<A>, agents: &[&A]) -> ContainmentTour {
    if containment.parent.is_empty() {
        return ContainmentTour {
            has_opaque: false,
            has_containment: false,
            chamber: Vec::new(),
            tin: Vec::new(),
            tout: Vec::new(),
        };
    }

    let n_agents = agents.len();
    let has_opaque = !containment.opaque.is_empty();
    let mut is_opaque = if has_opaque {
        vec![false; n_agents]
    } else {
        Vec::new()
    };
    if has_opaque {
        for_each_interned(agents, &containment.opaque, |id| {
            if let Some(slot) = is_opaque.get_mut(to_usize(id)) {
                *slot = true;
            }
        });
    }

    let mut parent_idx = vec![NONE_U32; n_agents];
    let mut child_pairs: Vec<(u32, u32)> = Vec::with_capacity(containment.parent.len());
    let mut child_lo = 0usize;
    let mut last_parent: Option<(&A, Option<u32>)> = None;
    for (child, par) in &containment.parent {
        let p_id = match last_parent {
            Some((prev, cached)) if prev == par => cached,
            _ => {
                let id = agents.binary_search(&par).ok().map(to_u32);
                last_parent = Some((par, id));
                id
            }
        };
        if let (Some(c_id), Some(p_id)) = (gallop_agent(agents, &mut child_lo, child), p_id) {
            if let Some(slot) = parent_idx.get_mut(to_usize(c_id)) {
                *slot = p_id;
            }
            child_pairs.push((p_id, c_id));
        }
    }
    let children = Csr::from_pairs(n_agents, &child_pairs);
    run_euler_dfs(n_agents, has_opaque, &is_opaque, &parent_idx, &children)
}

fn run_euler_dfs(
    n_agents: usize,
    has_opaque: bool,
    is_opaque: &[bool],
    parent_idx: &[u32],
    children: &Csr,
) -> ContainmentTour {
    let mut tin = vec![0u32; n_agents];
    let mut tout = vec![0u32; n_agents];
    let mut chamber = if has_opaque {
        vec![NONE_U32; n_agents]
    } else {
        Vec::new()
    };
    let mut timer = 0u32;
    let mut stack: Vec<(u32, usize, u32)> = Vec::new();

    for r in 0..n_agents {
        if parent_idx.get(r).copied().unwrap_or(NONE_U32) != NONE_U32 {
            continue;
        }
        let r_u32 = to_u32(r);
        if let Some(slot) = tin.get_mut(r) {
            *slot = timer;
        }
        timer = timer.saturating_add(1);
        let child_ch = if has_opaque && is_opaque.get(r).copied().unwrap_or(false) {
            r_u32
        } else {
            NONE_U32
        };
        let start_off = children.offsets.get(r).copied().unwrap_or(0);
        stack.push((r_u32, start_off, child_ch));

        while let Some((u, pos, cur_ch)) = stack.last_mut() {
            let u_idx = to_usize(*u);
            let end = children
                .offsets
                .get(u_idx.saturating_add(1))
                .copied()
                .unwrap_or(0);
            if *pos < end {
                let c = children.data.get(*pos).copied().unwrap_or(NONE_U32);
                *pos = pos.saturating_add(1);
                let inherited = *cur_ch;
                let c_idx = to_usize(c);
                if let Some(slot) = tin.get_mut(c_idx) {
                    *slot = timer;
                }
                timer = timer.saturating_add(1);
                if has_opaque && let Some(slot) = chamber.get_mut(c_idx) {
                    *slot = inherited;
                }
                let next_ch = if has_opaque && is_opaque.get(c_idx).copied().unwrap_or(false) {
                    c
                } else {
                    inherited
                };
                let c_start = children.offsets.get(c_idx).copied().unwrap_or(0);
                stack.push((c, c_start, next_ch));
            } else {
                if let Some(slot) = tout.get_mut(u_idx) {
                    *slot = timer;
                }
                stack.pop();
            }
        }
    }

    ContainmentTour {
        has_opaque,
        has_containment: true,
        chamber,
        tin,
        tout,
    }
}

/// Dense integer-interned snapshot of a [`super::PromiseGraph`] built once per graph pass.
///
/// - Agents `A` are mapped to dense indices `0..num_agents` (sorted by `A: Ord`).
/// - Promises are stored in strictly ascending `PromiseId` order as `0..num_promises`.
/// - Containment is flattened via iterative DFS into $O(1)$ Euler-tour intervals `(tin, tout)`
///   and $O(1)$ nearest-opaque-ancestor `chamber` IDs.
/// - Bilateral and superagent-interior candidate lists are pre-indexed in flat CSR arrays.
pub(super) struct DenseIndex<'a, A, V> {
    pub(super) agents: Vec<&'a A>,
    pub(super) promises: &'a [ErasedPromise<A, V>],
    pub(super) promiser: Vec<u32>,
    flags: Vec<u8>,
    pub(super) has_opaque: bool,
    has_containment: bool,
    chamber: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    targets: Csr,
    scopes: Csr,
    by_promiser_plus: Csr,
    by_promiser_minus: Csr,
    by_target_plus: Csr,
    by_target_minus: Csr,
    interior_visible: Csr,
}

struct DiscoveryBuffers {
    target_offsets: Vec<usize>,
    target_data: Vec<u32>,
    scope_offsets: Vec<usize>,
    scope_data: Vec<u32>,
    tgt_plus: Vec<(u32, u32)>,
    tgt_minus: Vec<(u32, u32)>,
    interior: Vec<(u32, u32)>,
}

impl DiscoveryBuffers {
    fn new(n_promises: usize, enabled: bool) -> Self {
        let cap = if enabled {
            n_promises.saturating_mul(2)
        } else {
            0
        };
        let off_cap = if enabled {
            n_promises.saturating_add(1)
        } else {
            0
        };
        let mut target_offsets = Vec::with_capacity(off_cap);
        let mut scope_offsets = Vec::with_capacity(off_cap);
        if enabled {
            target_offsets.push(0);
            scope_offsets.push(0);
        }
        Self {
            target_offsets,
            target_data: Vec::with_capacity(cap),
            scope_offsets,
            scope_data: Vec::new(),
            tgt_plus: Vec::with_capacity(cap),
            tgt_minus: Vec::with_capacity(cap),
            interior: Vec::new(),
        }
    }

    #[inline]
    fn record_interior(
        interior: &mut Vec<(u32, u32)>,
        tour: &ContainmentTour,
        a: u32,
        a_tin: u32,
        a_ch: u32,
        s_id: u32,
        p_idx: u32,
    ) {
        if s_id == a {
            return;
        }
        let s_idx = to_usize(s_id);
        let s_tin = tour.tin.get(s_idx).copied().unwrap_or(0);
        let s_tout = tour.tout.get(s_idx).copied().unwrap_or(0);
        if s_tin < a_tin && a_tin < s_tout {
            let no_wall = if tour.has_opaque {
                let s_ch = tour.chamber.get(s_idx).copied().unwrap_or(NONE_U32);
                s_ch == a_ch || s_ch == a || a_ch == s_id
            } else {
                true
            };
            if no_wall {
                interior.push((s_id, p_idx));
            }
        }
    }

    fn push_promise<A: Ord, V>(
        &mut self,
        p_idx: u32,
        a: u32,
        plus: bool,
        p: &ErasedPromise<A, V>,
        agents: &[&A],
        tour: &ContainmentTour,
    ) {
        let target_start = self.target_data.len();
        for_each_interned(agents, &p.target, |t_id| {
            self.target_data.push(t_id);
            if plus {
                self.tgt_plus.push((t_id, p_idx));
            } else {
                self.tgt_minus.push((t_id, p_idx));
            }
        });
        let target_end = self.target_data.len();
        self.target_offsets.push(target_end);

        let a_tin = if tour.has_containment {
            tour.tin.get(to_usize(a)).copied().unwrap_or(0)
        } else {
            0
        };
        let a_ch = if tour.has_opaque {
            tour.chamber.get(to_usize(a)).copied().unwrap_or(NONE_U32)
        } else {
            NONE_U32
        };

        if let Some(explicit_scope) = &p.scope {
            for_each_interned(agents, explicit_scope, |s_id| {
                self.scope_data.push(s_id);
                if tour.has_containment {
                    Self::record_interior(&mut self.interior, tour, a, a_tin, a_ch, s_id, p_idx);
                }
            });
        } else if tour.has_containment {
            // Default `scope == target`: reuse the just-interned `target_data` IDs with
            // zero duplicate `binary_search` calls and zero `scope_data` storage.
            if let Some(t_ids) = self.target_data.get(target_start..target_end) {
                for &s_id in t_ids {
                    Self::record_interior(&mut self.interior, tour, a, a_tin, a_ch, s_id, p_idx);
                }
            }
        }
        self.scope_offsets.push(self.scope_data.len());
    }
}

impl<'a, A: Ord, V> DenseIndex<'a, A, V> {
    pub(super) fn build(
        containment: &'a Containment<A>,
        promises: &'a [ErasedPromise<A, V>],
        full_discovery: bool,
    ) -> Self {
        let agents: Vec<&'a A> = containment.agents.iter().collect();
        let n_agents = agents.len();
        let n_promises = promises.len();

        let tour = build_containment_tour(containment, &agents);
        let mut owner_ids = Vec::with_capacity(n_promises);
        let mut flags = Vec::with_capacity(n_promises);
        let mut prom_plus_pairs: Vec<(u32, u32)> = Vec::with_capacity(n_promises);
        let mut prom_minus_pairs: Vec<(u32, u32)> = Vec::with_capacity(n_promises);
        let mut disc = DiscoveryBuffers::new(n_promises, full_discovery);
        let mut last_promiser: Option<(&A, u32)> = None;

        for (p_idx_usize, p) in promises.iter().enumerate() {
            let p_idx = to_u32(p_idx_usize);
            let a = match last_promiser {
                Some((prev, cached)) if prev == &p.promiser => cached,
                _ => {
                    let id = agents
                        .binary_search(&&p.promiser)
                        .ok()
                        .map_or(NONE_U32, to_u32);
                    last_promiser = Some((&p.promiser, id));
                    id
                }
            };
            let plus = p.polarity == Polarity::Plus;
            let mut flag = if plus { FLAG_IS_PLUS } else { 0 };
            if p.scope.is_some() {
                flag |= FLAG_EXPLICIT_SCOPE;
            }
            owner_ids.push(a);
            flags.push(flag);
            if plus {
                prom_plus_pairs.push((a, p_idx));
            } else {
                prom_minus_pairs.push((a, p_idx));
            }
            if full_discovery {
                disc.push_promise(p_idx, a, plus, p, &agents, &tour);
            }
        }

        let targets = if full_discovery {
            Csr::from_raw(disc.target_offsets, disc.target_data)
        } else {
            Csr::empty()
        };
        let scopes = if full_discovery {
            Csr::from_raw(disc.scope_offsets, disc.scope_data)
        } else {
            Csr::empty()
        };

        Self {
            agents,
            promises,
            promiser: owner_ids,
            flags,
            has_opaque: tour.has_opaque,
            has_containment: tour.has_containment,
            chamber: tour.chamber,
            tin: tour.tin,
            tout: tour.tout,
            targets,
            scopes,
            by_promiser_plus: Csr::from_pairs(n_agents, &prom_plus_pairs),
            by_promiser_minus: Csr::from_pairs(n_agents, &prom_minus_pairs),
            by_target_plus: Csr::from_pairs(n_agents, &disc.tgt_plus),
            by_target_minus: Csr::from_pairs(n_agents, &disc.tgt_minus),
            interior_visible: Csr::from_pairs(n_agents, &disc.interior),
        }
    }

    #[inline]
    fn is_plus(&self, p_idx: u32) -> bool {
        (self.flags.get(to_usize(p_idx)).copied().unwrap_or(0) & FLAG_IS_PLUS) != 0
    }

    #[inline]
    fn has_explicit_scope(&self, p_idx: u32) -> bool {
        (self.flags.get(to_usize(p_idx)).copied().unwrap_or(0) & FLAG_EXPLICIT_SCOPE) != 0
    }

    #[inline]
    pub(super) fn no_opaque_wall(&self, a: u32, b: u32) -> bool {
        if !self.has_opaque || a == b {
            return true;
        }
        let ca = self.chamber.get(to_usize(a)).copied().unwrap_or(NONE_U32);
        let cb = self.chamber.get(to_usize(b)).copied().unwrap_or(NONE_U32);
        ca == cb || ca == b || cb == a
    }

    /// Opaque-wall check when `b` may be an unregistered agent (`None`).
    #[inline]
    pub(super) fn no_opaque_wall_opt(&self, a: u32, b: Option<u32>) -> bool {
        if !self.has_opaque {
            return true;
        }
        b.map_or_else(
            || self.chamber.get(to_usize(a)).copied().unwrap_or(NONE_U32) == NONE_U32,
            |b_id| self.no_opaque_wall(a, b_id),
        )
    }

    /// Visits every element of sorted `set` along with its dense `Option<u32>` agent ID,
    /// using binary search on the first element and exponential galloping thereafter.
    #[inline]
    pub(super) fn for_each_agent_lookup<'b, F>(&self, set: &'b BTreeSet<A>, mut f: F)
    where
        F: FnMut(&'b A, Option<u32>),
    {
        let mut iter = set.iter();
        let Some(first) = iter.next() else {
            return;
        };
        let mut lo = match self.agents.binary_search(&first) {
            Ok(idx) => {
                f(first, Some(to_u32(idx)));
                idx.saturating_add(1)
            }
            Err(idx) => {
                f(first, None);
                idx
            }
        };
        for elem in iter {
            let id = gallop_agent(&self.agents, &mut lo, elem);
            f(elem, id);
        }
    }

    #[inline]
    pub(super) fn owned_count(&self, a: u32) -> usize {
        self.by_promiser_plus
            .slice(a)
            .len()
            .saturating_add(self.by_promiser_minus.slice(a).len())
    }

    #[inline]
    pub(super) fn owned_into(&self, a: u32, out: &mut Vec<u32>) {
        out.clear();
        out.extend_from_slice(self.by_promiser_plus.slice(a));
        out.extend_from_slice(self.by_promiser_minus.slice(a));
        if out.len() > 1 {
            out.sort_unstable();
        }
    }

    #[inline]
    fn is_superagent(&self, a: u32) -> bool {
        if !self.has_containment {
            return false;
        }
        let i = to_usize(a);
        let t_in = self.tin.get(i).copied().unwrap_or(0);
        let t_out = self.tout.get(i).copied().unwrap_or(0);
        t_in.saturating_add(1) < t_out
    }

    /// Collects all dependencies of `p_idx` into `out` in strictly ascending `PromiseId`
    /// (`d_idx`) order, using `seen_epoch` + `epoch` for $O(1)$ zero-allocation deduplication.
    pub(super) fn deps_into(
        &self,
        p_idx: u32,
        seen_epoch: &mut [u32],
        epoch: u32,
        out: &mut Vec<u32>,
    ) {
        out.clear();
        let Some(p) = self.promises.get(to_usize(p_idx)) else {
            return;
        };
        let Behavior::Computed(kernel) = &p.behavior else {
            return;
        };
        let a = self
            .promiser
            .get(to_usize(p_idx))
            .copied()
            .unwrap_or(NONE_U32);
        let p_plus = self.is_plus(p_idx);

        let mut try_emit = |d_idx: u32| {
            let d_u = to_usize(d_idx);
            let Some(slot) = seen_epoch.get_mut(d_u) else {
                return;
            };
            if *slot == epoch {
                return;
            }
            *slot = epoch;
            if let Some(d) = self.promises.get(d_u)
                && kernel.observes(d.as_ref())
            {
                out.push(d_idx);
            }
        };

        // 1. Own promises (`b == a`): unconditionally admissible (`a == b`), zero extra checks.
        for &d_idx in self.by_promiser_plus.slice(a) {
            if d_idx != p_idx {
                try_emit(d_idx);
            }
        }
        for &d_idx in self.by_promiser_minus.slice(a) {
            if d_idx != p_idx {
                try_emit(d_idx);
            }
        }

        // 2. Bilateral opposite-polarity bindings via minimum-degree join.
        let p_targets = self.targets.slice(p_idx);
        let opp_targeting_a = if p_plus {
            self.by_target_minus.slice(a)
        } else {
            self.by_target_plus.slice(a)
        };
        if !p_targets.is_empty() && !opp_targeting_a.is_empty() {
            if opp_targeting_a.len() <= p_targets.len().saturating_mul(2) {
                for &d_idx in opp_targeting_a {
                    if d_idx == p_idx {
                        continue;
                    }
                    let b = self
                        .promiser
                        .get(to_usize(d_idx))
                        .copied()
                        .unwrap_or(NONE_U32);
                    if b == a {
                        continue;
                    }
                    // `a ∈ d.target` already holds; default `scope == target` skips scope lookup.
                    if slice_contains_u32(p_targets, b)
                        && (!self.has_explicit_scope(d_idx)
                            || slice_contains_u32(self.scopes.slice(d_idx), a))
                        && self.no_opaque_wall(a, b)
                    {
                        try_emit(d_idx);
                    }
                }
            } else {
                let opp_by_promiser = if p_plus {
                    &self.by_promiser_minus
                } else {
                    &self.by_promiser_plus
                };
                for &b in p_targets {
                    if b == a || !self.no_opaque_wall(a, b) {
                        continue;
                    }
                    for &d_idx in opp_by_promiser.slice(b) {
                        if d_idx == p_idx {
                            continue;
                        }
                        if slice_contains_u32(self.targets.slice(d_idx), a)
                            && (!self.has_explicit_scope(d_idx)
                                || slice_contains_u32(self.scopes.slice(d_idx), a))
                        {
                            try_emit(d_idx);
                        }
                    }
                }
            }
        }

        // 3. Superagent interior emergence (`a ≺⁺ b`, pre-filtered by `a ∈ d.scope` & `no_wall`).
        if self.is_superagent(a) {
            for &d_idx in self.interior_visible.slice(a) {
                if d_idx != p_idx {
                    try_emit(d_idx);
                }
            }
        }

        if out.len() > 1 {
            out.sort_unstable();
        }
    }
}
