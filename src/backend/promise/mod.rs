//! `PromiseGraph` backend superagent coordinating storage, formal semantics,
//! static linting, and the swappable cached execution engine.

pub(super) mod engine;
mod kernel;
mod lint;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::fmt;

pub use engine::ResolvedCore;
pub use kernel::PromiseCore;

use crate::backend::cache::PlanCache;
use crate::backend::containment::Containment;
use crate::backend::repr::search::{to_u32, to_usize};
use crate::promise::{
    ContainmentError, CycleError, Diagnostic, PromiseHandle, PromiseId, PromiseRef,
};
use engine::index::DenseIndex;
use engine::{CompiledPlan, build_plan, execute_plan};
use kernel::{Behavior, ErasedPromise};

struct DepContext<'a, A> {
    chambers: BTreeMap<&'a A, Option<&'a A>>,
    superagents: BTreeSet<&'a A>,
}

/// Internal backing of [`crate::promise::PromiseGraph<A, V>`].
pub struct PromiseGraphCore<A, V> {
    containment: Containment<A>,
    /// Promises kept strictly sorted by `id` ($O(1)$ append fast path on monotonic `PromiseId`).
    promises: Vec<ErasedPromise<A, V>>,
    /// Transparent lazy plan cache invalidated automatically on every `&mut self` mutation.
    plan_cache: PlanCache<Result<CompiledPlan<A>, CycleError<PromiseId>>>,
}

impl<A: Clone, V> Clone for PromiseGraphCore<A, V> {
    fn clone(&self) -> Self {
        Self {
            containment: self.containment.clone(),
            promises: self.promises.clone(),
            plan_cache: self.plan_cache.clone(),
        }
    }
}

#[allow(clippy::missing_fields_in_debug)]
impl<A: fmt::Debug, V> fmt::Debug for PromiseGraphCore<A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PromiseGraph")
            .field("agents", &self.containment.agents)
            .field("parent", &self.containment.parent)
            .field("opaque", &self.containment.opaque)
            .field("promises", &self.promises.len())
            .finish()
    }
}

impl<A: Ord + Clone, V> Default for PromiseGraphCore<A, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Ord + Clone, V> PromiseGraphCore<A, V> {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            containment: Containment::new(),
            promises: Vec::new(),
            plan_cache: PlanCache::new(),
        }
    }

    #[inline]
    fn get_promise(&self, id: PromiseId) -> Option<&ErasedPromise<A, V>> {
        let idx = self.promises.binary_search_by_key(&id, |p| p.id).ok()?;
        self.promises.get(idx)
    }

    #[inline]
    fn insert_promise(&mut self, p: ErasedPromise<A, V>) {
        if self.promises.last().is_none_or(|last| last.id < p.id) {
            self.promises.push(p);
            return;
        }
        match self.promises.binary_search_by_key(&p.id, |x| x.id) {
            Ok(idx) => {
                if let Some(slot) = self.promises.get_mut(idx) {
                    *slot = p;
                }
            }
            Err(idx) => self.promises.insert(idx, p),
        }
    }

    pub(crate) fn add_agent(&mut self, agent: A) {
        self.plan_cache.clear();
        self.containment.add_agent(agent);
    }

    pub(crate) fn set_opaque(&mut self, agent: A, opaque: bool) {
        self.plan_cache.clear();
        self.containment.set_opaque(agent, opaque);
    }

    pub(crate) fn contain(&mut self, superagent: A, child: A) -> Result<(), ContainmentError<A>> {
        self.containment.contain(superagent, child)?;
        self.plan_cache.clear();
        Ok(())
    }

    pub(crate) fn add_promise<B: Send + Sync + 'static>(
        &mut self,
        promise: PromiseCore<A, B, V>,
    ) -> PromiseHandle<B> {
        self.plan_cache.clear();
        let handle = promise.handle();
        self.containment.add_agent(promise.inner.promiser.clone());
        self.insert_promise(promise.inner);
        handle
    }

    pub(crate) fn merge(&mut self, other: Self) -> Result<(), ContainmentError<A>> {
        self.plan_cache.clear();
        for a in other.containment.agents {
            self.containment.add_agent(a);
        }
        for a in other.containment.opaque {
            self.containment.set_opaque(a, true);
        }
        for (child, parent) in other.containment.parent {
            self.containment.contain(parent, child)?;
        }
        self.promises.reserve(other.promises.len());
        for p in other.promises {
            self.containment.add_agent(p.promiser.clone());
            self.insert_promise(p);
        }
        Ok(())
    }

    #[must_use]
    pub(crate) const fn agents(&self) -> &BTreeSet<A> {
        &self.containment.agents
    }

    #[must_use]
    pub(crate) fn parent_of<Q>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.parent_of(agent)
    }

    #[must_use]
    pub(crate) fn is_opaque<Q>(&self, agent: &Q) -> bool
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.is_opaque(agent)
    }

    #[must_use]
    pub(crate) fn promise(&self, id: PromiseId) -> Option<PromiseRef<'_, A>> {
        self.get_promise(id).map(ErasedPromise::as_ref)
    }

    pub(crate) fn promises(&self) -> impl Iterator<Item = PromiseRef<'_, A>> {
        self.promises.iter().map(ErasedPromise::as_ref)
    }

    pub(crate) fn promises_by<'a>(
        &'a self,
        agent: &'a A,
    ) -> impl Iterator<Item = PromiseRef<'a, A>> {
        self.promises
            .iter()
            .filter(move |p| &p.promiser == agent)
            .map(ErasedPromise::as_ref)
    }

    #[must_use]
    pub(crate) fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
        self.containment.no_opaque_wall(a, b)
    }

    #[must_use]
    pub(crate) fn chamber_of<Q>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.chamber_of(agent)
    }

    #[must_use]
    pub(crate) fn chamber_map(&self) -> BTreeMap<A, Option<A>> {
        self.containment.chamber_map()
    }

    #[must_use]
    pub(crate) const fn parents(&self) -> &BTreeMap<A, A> {
        &self.containment.parent
    }

    #[must_use]
    pub(crate) const fn opaque_agents(&self) -> &BTreeSet<A> {
        &self.containment.opaque
    }

    #[must_use]
    pub(crate) fn is_strict_ancestor<Q>(&self, ancestor: &Q, descendant: &Q) -> bool
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.is_strict_ancestor(ancestor, descendant)
    }

    #[must_use]
    pub(crate) fn in_scope(&self, observer: &A, id: PromiseId) -> bool {
        self.get_promise(id)
            .is_some_and(|p| &p.promiser == observer || p.effective_scope().contains(observer))
    }

    #[must_use]
    pub(crate) fn can_observe(&self, observer: &A, id: PromiseId) -> bool {
        self.get_promise(id).is_some_and(|p| {
            (&p.promiser == observer || p.effective_scope().contains(observer))
                && self.containment.no_opaque_wall(observer, &p.promiser)
        })
    }

    #[must_use]
    pub(crate) fn can_depend(&self, promise_id: PromiseId, dep_id: PromiseId) -> bool {
        let Some(p) = self.get_promise(promise_id) else {
            return false;
        };
        let Some(d) = self.get_promise(dep_id) else {
            return false;
        };
        if d.id == p.id {
            return false;
        }
        let a = &p.promiser;
        let b = &d.promiser;
        if a == b {
            return true;
        }
        if p.polarity != d.polarity && p.target.contains(b) && d.target.contains(a) {
            return d.scope.as_ref().is_none_or(|s| s.contains(a))
                && self.containment.no_opaque_wall(a, b);
        }
        d.effective_scope().contains(a)
            && self.containment.no_opaque_wall(a, b)
            && self.containment.is_strict_ancestor(a, b)
    }

    fn dep_context(&self) -> DepContext<'_, A> {
        DepContext {
            chambers: self.containment.chamber_map_ref(),
            superagents: self.containment.superagents_ref(),
        }
    }

    #[inline]
    fn can_depend_with_cached(
        &self,
        p: &ErasedPromise<A, V>,
        ca: Option<&A>,
        a_is_super: bool,
        d: &ErasedPromise<A, V>,
        ctx: &DepContext<'_, A>,
    ) -> bool {
        if d.id == p.id {
            return false;
        }
        let a = &p.promiser;
        let b = &d.promiser;
        if a == b {
            return true;
        }
        if p.polarity != d.polarity && p.target.contains(b) && d.target.contains(a) {
            return d.scope.as_ref().is_none_or(|s| s.contains(a))
                && Containment::no_opaque_wall_with_cached(&ctx.chambers, a, ca, b);
        }
        a_is_super
            && d.effective_scope().contains(a)
            && Containment::no_opaque_wall_with_cached(&ctx.chambers, a, ca, b)
            && self.containment.is_strict_ancestor(a, b)
    }

    fn visit_deps_for<'a, F>(
        &'a self,
        p: &'a ErasedPromise<A, V>,
        ctx: &DepContext<'a, A>,
        mut f: F,
    ) where
        F: FnMut(&'a ErasedPromise<A, V>),
    {
        let Behavior::Computed(kernel) = &p.behavior else {
            return;
        };
        let a = &p.promiser;
        let ca = if ctx.chambers.is_empty() {
            None
        } else {
            ctx.chambers.get(a).copied().flatten()
        };
        let a_is_super = !ctx.superagents.is_empty() && ctx.superagents.contains(a);
        for d in &self.promises {
            if self.can_depend_with_cached(p, ca, a_is_super, d, ctx) && kernel.observes(d.as_ref())
            {
                f(d);
            }
        }
    }

    #[inline]
    pub(in crate::backend) const fn promise_count(&self) -> usize {
        self.promises.len()
    }

    /// Visits every directed dependency edge `(dep, promise)`, reusing the cached
    /// acyclic plan when already warm and falling back to [`DenseIndex`] otherwise.
    pub(in crate::backend) fn visit_all_dependencies<F>(&self, mut f: F)
    where
        F: FnMut(PromiseId, PromiseId),
    {
        if self.promises.is_empty() {
            return;
        }
        if let Some(Ok(plan)) = self.plan_cache.get() {
            for (&step, dep_slice) in plan.steps.iter().zip(plan.step_deps.iter_slices()) {
                let Some(p) = self.promises.get(to_usize(step.promise)) else {
                    continue;
                };
                for &d_idx in dep_slice {
                    if let Some(dep) = self.promises.get(to_usize(d_idx)) {
                        f(dep.id, p.id);
                    }
                }
            }
            return;
        }
        let idx = DenseIndex::build(&self.containment, &self.promises, true);
        let n = idx.promises.len();
        let mut seen_epoch = vec![0u32; n];
        let mut deps_buf: Vec<u32> = Vec::new();
        for (p_i, p) in idx.promises.iter().enumerate() {
            let epoch = to_u32(p_i.saturating_add(1));
            idx.deps_into(to_u32(p_i), &mut seen_epoch, epoch, &mut deps_buf);
            for &d_idx in &deps_buf {
                if let Some(dep) = idx.promises.get(to_usize(d_idx)) {
                    f(dep.id, p.id);
                }
            }
        }
    }

    #[must_use]
    pub(crate) fn dependencies_of(&self, id: PromiseId) -> Vec<PromiseId> {
        let Ok(p_i) = self.promises.binary_search_by_key(&id, |p| p.id) else {
            return Vec::new();
        };
        let Some(p) = self.promises.get(p_i) else {
            return Vec::new();
        };
        if matches!(p.behavior, Behavior::Fixed(_)) {
            return Vec::new();
        }
        if let Some(Ok(plan)) = self.plan_cache.get()
            && let Some(step_i) = plan.steps.iter().position(|s| s.promise == to_u32(p_i))
        {
            return plan
                .step_deps
                .slice(to_u32(step_i))
                .iter()
                .filter_map(|&d_idx| self.promises.get(to_usize(d_idx)).map(|d| d.id))
                .collect();
        }
        let ctx = self.dep_context();
        let mut out = Vec::new();
        self.visit_deps_for(p, &ctx, |dep| out.push(dep.id));
        out
    }

    #[must_use]
    pub(crate) fn lint(&self) -> Vec<Diagnostic<A, PromiseId>> {
        lint::lint_graph(&self.containment, &self.promises)
    }

    pub(crate) fn stratify(&self) -> Result<BTreeMap<PromiseId, usize>, CycleError<PromiseId>> {
        self.plan_cache.with_plan(
            || build_plan(&self.containment, &self.promises),
            |plan| match plan {
                Ok(compiled) => Ok(compiled
                    .ids
                    .iter()
                    .copied()
                    .zip(compiled.ranks.iter().copied())
                    .collect()),
                Err(err) => Err(err.clone()),
            },
        )
    }

    pub(crate) fn resolve<F>(&self, assess: F) -> Result<ResolvedCore<A>, CycleError<PromiseId>>
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        self.plan_cache.with_plan(
            || build_plan(&self.containment, &self.promises),
            |plan| match plan {
                Ok(compiled) => Ok(execute_plan(&self.promises, compiled, assess)),
                Err(err) => Err(err.clone()),
            },
        )
    }
}
