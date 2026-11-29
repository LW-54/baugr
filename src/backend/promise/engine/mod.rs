//! Swappable internal execution engine (`CompiledPlan`, Kahn stratification,
//! columnar execution, and zero-copy `ResolvedCore`).

pub(in crate::backend::promise) mod columns;
pub(in crate::backend::promise) mod index;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use core::any::{Any, TypeId};
use core::fmt;

use crate::backend::containment::Containment;
use crate::backend::promise::kernel::{Behavior, ComputedKernel, ErasedPromise};
use crate::backend::repr::csr::Csr;
use crate::backend::repr::search::{to_u32, to_usize};
use crate::promise::{CycleError, Observed, PromiseHandle, PromiseId, PromiseRef};
use columns::{BodyColumn, BodyLoc, ColumnPlanner, ColumnSpec, is_loc_active, lookup_body};
use index::DenseIndex;

/// Output of a single-pass dense Kahn stratification retaining CSR dependencies.
struct DenseStratification {
    ranks: Vec<usize>,
    deps: Csr,
}

/// Hot 12-byte execution step stored sequentially in batched topological order
/// `(rank, kernel_type_id, promise)` for computed promises only (`Fixed` skipped).
#[derive(Clone, Copy)]
pub(in crate::backend::promise) struct StepLoc {
    pub(in crate::backend::promise) promise: u32,
    col: u32,
    slot: u32,
}

/// Internal acyclic execution plan lazily compiled and cached inside `PromiseGraphCore`.
pub(in crate::backend::promise) struct CompiledPlan<A> {
    pub(in crate::backend::promise) ids: Arc<[PromiseId]>,
    locs: Arc<[BodyLoc]>,
    fixed: Arc<[Arc<dyn Any + Send + Sync>]>,
    owners: Arc<[A]>,
    pub(in crate::backend::promise) ranks: Arc<[usize]>,
    column_specs: Vec<ColumnSpec>,
    pub(in crate::backend::promise) steps: Vec<StepLoc>,
    pub(in crate::backend::promise) step_deps: Csr,
}

/// Internal backing of [`crate::promise::Resolved<A>`].
pub struct ResolvedCore<A> {
    ids: Arc<[PromiseId]>,
    locs: Arc<[BodyLoc]>,
    fixed: Arc<[Arc<dyn Any + Send + Sync>]>,
    columns: Vec<Box<dyn BodyColumn>>,
    owners: Arc<[A]>,
    ranks: Arc<[usize]>,
}

impl<A: fmt::Debug> fmt::Debug for ResolvedCore<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let active: BTreeMap<PromiseId, bool> = self
            .ids
            .iter()
            .zip(self.locs.iter())
            .map(|(id, &loc)| (*id, is_loc_active(loc, &self.columns)))
            .collect();
        let strata: BTreeMap<PromiseId, usize> = self.strata().collect();
        f.debug_struct("Resolved")
            .field("active", &active)
            .field("strata", &strata)
            .finish_non_exhaustive()
    }
}

impl<A> ResolvedCore<A> {
    #[inline]
    #[must_use]
    pub(crate) fn len(&self) -> usize {
        self.ids.len()
    }

    #[inline]
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.ids.is_empty()
    }

    #[inline]
    #[must_use]
    pub(crate) fn get<B: 'static>(&self, handle: PromiseHandle<B>) -> Option<&B> {
        self.get_by_id(handle.id())
    }

    #[inline]
    #[must_use]
    pub(crate) fn get_by_id<B: 'static>(&self, id: PromiseId) -> Option<&B> {
        let idx = self.ids.binary_search(&id).ok()?;
        let loc = *self.locs.get(idx)?;
        if let Some(f_i) = loc.as_fixed() {
            self.fixed.get(to_usize(f_i))?.downcast_ref::<B>()
        } else if let Some((col, slot)) = loc.as_column() {
            self.columns
                .get(to_usize(col))?
                .as_any()
                .downcast_ref::<Vec<Option<B>>>()?
                .get(to_usize(slot))?
                .as_ref()
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub(crate) fn is_active(&self, id: PromiseId) -> bool {
        self.ids
            .binary_search(&id)
            .ok()
            .and_then(|idx| self.locs.get(idx).copied())
            .is_some_and(|loc| is_loc_active(loc, &self.columns))
    }

    #[inline]
    #[must_use]
    pub(crate) fn stratum(&self, id: PromiseId) -> Option<usize> {
        let idx = self.ids.binary_search(&id).ok()?;
        self.ranks.get(idx).copied()
    }

    #[inline]
    pub(crate) fn strata(&self) -> impl ExactSizeIterator<Item = (PromiseId, usize)> + '_ {
        self.ids.iter().copied().zip(self.ranks.iter().copied())
    }
}

impl<A: Eq> ResolvedCore<A> {
    pub(crate) fn by_agent<'a>(&'a self, agent: &'a A) -> impl Iterator<Item = PromiseId> + 'a {
        self.ids
            .iter()
            .zip(self.owners.iter())
            .filter(move |(_, owner)| *owner == agent)
            .map(|(id, _)| *id)
    }
}

fn stratify_dense<A: Ord + Clone, V>(
    containment: &Containment<A>,
    promises: &[ErasedPromise<A, V>],
) -> Result<DenseStratification, CycleError<PromiseId>> {
    let idx = DenseIndex::build(containment, promises, true);
    let n = promises.len();
    if n == 0 {
        return Ok(DenseStratification {
            ranks: Vec::new(),
            deps: Csr::empty(),
        });
    }

    let mut in_deg = vec![0u32; n];
    let mut rev_edges: Vec<(u32, u32)> = Vec::with_capacity(n.saturating_mul(2));
    let mut dep_offsets = Vec::with_capacity(n.saturating_add(1));
    dep_offsets.push(0usize);
    let mut dep_data: Vec<u32> = Vec::with_capacity(n.saturating_mul(2));

    let mut seen_epoch = vec![0u32; n];
    let mut deps_buf: Vec<u32> = Vec::new();
    for p_i in 0..n {
        let p_u32 = to_u32(p_i);
        let epoch = to_u32(p_i.saturating_add(1));
        idx.deps_into(p_u32, &mut seen_epoch, epoch, &mut deps_buf);
        if let Some(slot) = in_deg.get_mut(p_i) {
            *slot = to_u32(deps_buf.len());
        }
        for &d_idx in &deps_buf {
            rev_edges.push((d_idx, p_u32));
        }
        dep_data.extend_from_slice(&deps_buf);
        dep_offsets.push(dep_data.len());
    }

    let dependents = Csr::from_pairs(n, &rev_edges);

    let mut queue: Vec<u32> = Vec::with_capacity(n);
    for (p_i, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            queue.push(to_u32(p_i));
        }
    }
    let mut ranks = vec![0usize; n];
    let mut head = 0usize;

    while let Some(&u) = queue.get(head) {
        head = head.saturating_add(1);
        let u_rank = ranks.get(to_usize(u)).copied().unwrap_or(0);
        let candidate = u_rank.saturating_add(1);
        for &v in dependents.slice(u) {
            let v_i = to_usize(v);
            if let Some(slot) = ranks.get_mut(v_i)
                && candidate > *slot
            {
                *slot = candidate;
            }
            if let Some(deg) = in_deg.get_mut(v_i) {
                *deg = deg.saturating_sub(1);
                if *deg == 0 {
                    queue.push(v);
                }
            }
        }
    }

    if head < n {
        let cycle = in_deg
            .iter()
            .enumerate()
            .filter_map(|(i, &deg)| (deg > 0).then(|| promises.get(i).map(|p| p.id)).flatten())
            .collect();
        return Err(CycleError { cycle });
    }

    Ok(DenseStratification {
        ranks,
        deps: Csr::from_raw(dep_offsets, dep_data),
    })
}

fn build_fixed_plan<A: Clone, V>(promises: &[ErasedPromise<A, V>]) -> CompiledPlan<A> {
    let n = promises.len();
    let mut locs = Vec::with_capacity(n);
    let mut fixed = Vec::with_capacity(n);
    for p in promises {
        if let Behavior::Fixed(val) = &p.behavior {
            locs.push(BodyLoc::fixed(to_u32(fixed.len())));
            fixed.push(Arc::clone(val));
        }
    }
    let ids: Arc<[PromiseId]> = promises.iter().map(|p| p.id).collect();
    let owners: Arc<[A]> = promises.iter().map(|p| p.promiser.clone()).collect();
    CompiledPlan {
        ids,
        locs: Arc::from(locs),
        fixed: Arc::from(fixed),
        owners,
        ranks: Arc::from(vec![0usize; n]),
        column_specs: Vec::new(),
        steps: Vec::new(),
        step_deps: Csr::empty(),
    }
}

/// Builds the internal acyclic execution plan (automatically fast-pathing empty and
/// all-`Fixed` graphs, and batching computed closures by `(rank, kernel_type_id, p_i)`).
pub(in crate::backend::promise) fn build_plan<A: Ord + Clone, V>(
    containment: &Containment<A>,
    promises: &[ErasedPromise<A, V>],
) -> Result<CompiledPlan<A>, CycleError<PromiseId>> {
    let n = promises.len();
    if n == 0 {
        return Ok(CompiledPlan {
            ids: Arc::from([]),
            locs: Arc::from([]),
            fixed: Arc::from([]),
            owners: Arc::from([]),
            ranks: Arc::from([]),
            column_specs: Vec::new(),
            steps: Vec::new(),
            step_deps: Csr::empty(),
        });
    }

    // All-`Fixed` fast path: unconditional promises have zero dependencies, so skip
    // index building, containment DFS, and Kahn stratification completely.
    if promises
        .iter()
        .all(|p| matches!(p.behavior, Behavior::Fixed(_)))
    {
        return Ok(build_fixed_plan(promises));
    }

    let DenseStratification { ranks, deps } = stratify_dense(containment, promises)?;
    let mut planner = ColumnPlanner::new();
    let mut locs = vec![BodyLoc::fixed(0); n];
    let mut computed_keys: Vec<(u32, TypeId, u32)> = Vec::with_capacity(n);

    for (p_i, (p, &rank)) in promises.iter().zip(&ranks).enumerate() {
        match &p.behavior {
            Behavior::Fixed(val) => {
                if let Some(slot) = locs.get_mut(p_i) {
                    *slot = planner.add_fixed(Arc::clone(val));
                }
            }
            Behavior::Computed(kernel) => {
                computed_keys.push((to_u32(rank), kernel.kernel_type_id(), to_u32(p_i)));
            }
        }
    }

    // Batch identical closure types within each stratum for BTB & L1i/L1d locality
    // (valid under `stratification_independent`: every dep has strictly smaller `rank`).
    if computed_keys.len() > 1 {
        computed_keys.sort_unstable();
    }

    let mut steps = Vec::with_capacity(computed_keys.len());
    let mut step_dep_offsets = Vec::with_capacity(computed_keys.len().saturating_add(1));
    step_dep_offsets.push(0usize);
    let mut step_dep_data = Vec::with_capacity(deps.data_len());

    for (_, _, p_u32) in computed_keys {
        let p_i = to_usize(p_u32);
        let Some(p) = promises.get(p_i) else {
            continue;
        };
        if let Behavior::Computed(kernel) = &p.behavior {
            let loc = planner.add_computed(p.body_type_id, kernel.make_pair_fn());
            if let Some(slot) = locs.get_mut(p_i) {
                *slot = loc;
            }
            if let Some((col, slot)) = loc.as_column() {
                steps.push(StepLoc {
                    promise: p_u32,
                    col,
                    slot,
                });
                step_dep_data.extend_from_slice(deps.slice(p_u32));
                step_dep_offsets.push(step_dep_data.len());
            }
        }
    }
    let step_deps = Csr::from_raw(step_dep_offsets, step_dep_data);

    let ids: Arc<[PromiseId]> = promises.iter().map(|p| p.id).collect();
    let owners: Arc<[A]> = promises.iter().map(|p| p.promiser.clone()).collect();

    Ok(CompiledPlan {
        ids,
        locs: Arc::from(locs),
        fixed: Arc::from(planner.fixed),
        owners,
        ranks: Arc::from(ranks),
        column_specs: planner.specs,
        steps,
        step_deps,
    })
}

#[inline]
fn build_observed<'a, A, V, F>(
    promises: &'a [ErasedPromise<A, V>],
    plan: &'a CompiledPlan<A>,
    columns: &'a [Box<dyn BodyColumn>],
    observer: &A,
    d_idx: u32,
    assess: &mut F,
) -> Option<Observed<'a, A, V>>
where
    F: FnMut(&A, PromiseRef<'_, A>) -> V,
{
    let d_i = to_usize(d_idx);
    let dep = promises.get(d_i)?;
    let dep_ref = dep.as_ref();
    let body = plan
        .locs
        .get(d_i)
        .and_then(|&loc| lookup_body(loc, &plan.fixed, columns));
    let assessment = assess(observer, dep_ref);
    Some(Observed::from_parts(dep_ref, body, assessment))
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn eval_step<A, V, F>(
    promises: &[ErasedPromise<A, V>],
    plan: &CompiledPlan<A>,
    columns: &[Box<dyn BodyColumn>],
    observer: &A,
    kernel: &dyn ComputedKernel<A, V>,
    dep_slice: &[u32],
    staging: &mut dyn Any,
    assess: &mut F,
) -> bool
where
    F: FnMut(&A, PromiseRef<'_, A>) -> V,
{
    match dep_slice {
        [] => kernel.eval_into(&[], staging),
        &[d0] => {
            if let Some(o0) = build_observed(promises, plan, columns, observer, d0, assess) {
                kernel.eval_into(&[o0], staging)
            } else {
                kernel.eval_into(&[], staging)
            }
        }
        &[d0, d1] => {
            if let (Some(o0), Some(o1)) = (
                build_observed(promises, plan, columns, observer, d0, assess),
                build_observed(promises, plan, columns, observer, d1, assess),
            ) {
                kernel.eval_into(&[o0, o1], staging)
            } else {
                kernel.eval_into(&[], staging)
            }
        }
        &[d0, d1, d2] => {
            if let (Some(o0), Some(o1), Some(o2)) = (
                build_observed(promises, plan, columns, observer, d0, assess),
                build_observed(promises, plan, columns, observer, d1, assess),
                build_observed(promises, plan, columns, observer, d2, assess),
            ) {
                kernel.eval_into(&[o0, o1, o2], staging)
            } else {
                kernel.eval_into(&[], staging)
            }
        }
        &[d0, d1, d2, d3] => {
            if let (Some(o0), Some(o1), Some(o2), Some(o3)) = (
                build_observed(promises, plan, columns, observer, d0, assess),
                build_observed(promises, plan, columns, observer, d1, assess),
                build_observed(promises, plan, columns, observer, d2, assess),
                build_observed(promises, plan, columns, observer, d3, assess),
            ) {
                kernel.eval_into(&[o0, o1, o2, o3], staging)
            } else {
                kernel.eval_into(&[], staging)
            }
        }
        many => {
            let mut obs_slice: Vec<Observed<'_, A, V>> = Vec::with_capacity(many.len());
            for &d_idx in many {
                if let Some(obs) = build_observed(promises, plan, columns, observer, d_idx, assess)
                {
                    obs_slice.push(obs);
                }
            }
            kernel.eval_into(&obs_slice, staging)
        }
    }
}

/// Executes a compiled acyclic plan under subjective assessment `assess`.
pub(in crate::backend::promise) fn execute_plan<A, V, F>(
    promises: &[ErasedPromise<A, V>],
    plan: &CompiledPlan<A>,
    mut assess: F,
) -> ResolvedCore<A>
where
    F: FnMut(&A, PromiseRef<'_, A>) -> V,
{
    if plan.steps.is_empty() {
        return ResolvedCore {
            ids: Arc::clone(&plan.ids),
            locs: Arc::clone(&plan.locs),
            fixed: Arc::clone(&plan.fixed),
            columns: Vec::new(),
            owners: Arc::clone(&plan.owners),
            ranks: Arc::clone(&plan.ranks),
        };
    }

    let k = plan.column_specs.len();
    let mut columns: Vec<Box<dyn BodyColumn>> = Vec::with_capacity(k);
    let mut staging: Vec<Box<dyn Any + Send + Sync>> = Vec::with_capacity(k);
    for &spec in &plan.column_specs {
        let (col, stage) = spec.alloc_pair();
        columns.push(col);
        staging.push(stage);
    }

    for (&step, dep_slice) in plan.steps.iter().zip(plan.step_deps.iter_slices()) {
        let Some(p) = promises.get(to_usize(step.promise)) else {
            continue;
        };
        let Behavior::Computed(kernel) = &p.behavior else {
            continue;
        };
        let col_i = to_usize(step.col);
        let Some(stage) = staging.get_mut(col_i) else {
            continue;
        };
        let active = eval_step(
            promises,
            plan,
            &columns,
            &p.promiser,
            kernel.as_ref(),
            dep_slice,
            stage.as_mut(),
            &mut assess,
        );
        if active && let Some(col) = columns.get_mut(col_i) {
            col.commit_slot(stage.as_mut(), to_usize(step.slot));
        }
    }

    ResolvedCore {
        ids: Arc::clone(&plan.ids),
        locs: Arc::clone(&plan.locs),
        fixed: Arc::clone(&plan.fixed),
        columns,
        owners: Arc::clone(&plan.owners),
        ranks: Arc::clone(&plan.ranks),
    }
}
