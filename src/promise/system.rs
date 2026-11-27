//! [`PromiseSystem`] builder, O(1)-chamber compatibility index, tight phantom-edge-free
//! dependency extraction, and complete static linting.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::convert::Infallible;
use core::fmt;

use super::cond::{Cond, Obs};
use super::hierarchy::{Hierarchy, HierarchyError};
use super::{
    AgentSet, AlgebraPromise, Body, BodyAlgebra, ConditionWarning, DeriveAlgebra,
    IncompleteInfoWarning, Promise, PromiseMap, Spec,
};

/// Precomputed conservative static compatibility index for a [`PromiseSystem`].
///
/// Stores:
/// - `visible_partners`: polarity-polymorphic visible partner promises for [`Obs::Bindings`]
///   (compatible offers for a `Use` promise, or compatible visible uses for an `Offer` promise).
/// - `uses_for_offer`: all statically bindable consumer uses per offer (for [`Resolved::bindings`]).
pub struct CompatIndex<P> {
    pub visible_partners: BTreeMap<P, Vec<P>>,
    pub uses_for_offer: BTreeMap<P, Vec<P>>,
}

/// Complete autonomous agent & conditional promise system.
///
/// The rule type parameter `R` defaults to [`Infallible`] for purely static systems
/// (constructed via [`PromiseSystem::new`]). Systems using value-derived promises
/// (`±f(obs)`) instantiate `R` via [`PromiseSystem::with_rules`].
pub struct PromiseSystem<A, P, D: BodyAlgebra, R = Infallible> {
    pub(crate) hierarchy: Hierarchy<A>,
    pub(crate) promises: PromiseMap<A, P, D, R>,
    pub(crate) algebra: D,
}

impl<A, P, D, R> Clone for PromiseSystem<A, P, D, R>
where
    A: Clone,
    P: Clone,
    D: BodyAlgebra + Clone,
    D::Offer: Clone,
    D::Use: Clone,
    R: Clone,
{
    fn clone(&self) -> Self {
        Self {
            hierarchy: self.hierarchy.clone(),
            promises: self.promises.clone(),
            algebra: self.algebra.clone(),
        }
    }
}

impl<A, P, D, R> fmt::Debug for PromiseSystem<A, P, D, R>
where
    A: fmt::Debug,
    P: fmt::Debug,
    D: BodyAlgebra + fmt::Debug,
    D::Offer: fmt::Debug,
    D::Use: fmt::Debug,
    R: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PromiseSystem")
            .field("agents", &self.hierarchy.agents)
            .field("parent", &self.hierarchy.parent)
            .field("opaque_superagents", &self.hierarchy.opaque_superagents)
            .field("promises", &self.promises)
            .field("algebra", &self.algebra)
            .finish()
    }
}

impl<A: Ord + Clone, P: Ord + Clone, D: BodyAlgebra> PromiseSystem<A, P, D, Infallible> {
    /// Creates an empty static promise system parameterized by `algebra`.
    #[must_use]
    pub const fn new(algebra: D) -> Self {
        Self::with_rules(algebra)
    }
}

impl<A: Ord + Clone, P: Ord + Clone, D: BodyAlgebra, R> PromiseSystem<A, P, D, R> {
    /// Creates an empty promise system supporting fixed, conditional, and value-derived
    /// promises (`±b`, `±b | C`, `±f(obs)`) parameterized by rule type `R`.
    #[must_use]
    pub const fn with_rules(algebra: D) -> Self {
        Self {
            hierarchy: Hierarchy::new(),
            promises: BTreeMap::new(),
            algebra,
        }
    }

    /// Registers an autonomous agent.
    pub fn add_agent(&mut self, agent: A) {
        self.hierarchy.add_agent(agent);
    }

    /// Registers a dressed superagent with explicit `opaque` boundary control
    /// (`arXiv:1505.01716v1` §3.7).
    pub fn add_superagent(&mut self, superagent: A, opaque: bool) {
        self.hierarchy.add_superagent(superagent, opaque);
    }

    /// Places `child` inside `superagent` (`superagent +Contains child`).
    ///
    /// Idempotent when `child` is already contained in `superagent`.
    ///
    /// # Errors
    /// Returns [`HierarchyError::SelfContainment`] if `superagent == child`,
    /// [`HierarchyError::AlreadyContained`] if `child` belongs to a different superagent,
    /// or [`HierarchyError::Cycle`] if `child` is already an ancestor of `superagent`.
    pub fn contain(&mut self, superagent: A, child: A) -> Result<(), HierarchyError<A>> {
        self.hierarchy.contain(superagent, child)
    }

    /// Inserts a promise into the system (also registering its promiser).
    ///
    /// Returns the previously registered promise with the same identifier, if any.
    pub fn add_promise(
        &mut self,
        promise: AlgebraPromise<A, P, D, R>,
    ) -> Option<AlgebraPromise<A, P, D, R>> {
        self.hierarchy.add_agent(promise.promiser.clone());
        self.promises.insert(promise.id.clone(), promise)
    }

    /// Returns all registered agents.
    #[must_use]
    pub const fn agents(&self) -> &BTreeSet<A> {
        &self.hierarchy.agents
    }

    /// Returns the superagent containment parent map (`child -> superagent`).
    #[must_use]
    pub const fn parents(&self) -> &BTreeMap<A, A> {
        &self.hierarchy.parent
    }

    /// Returns the immediate containing superagent of `agent`, if any.
    #[must_use]
    pub fn parent_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
    {
        self.hierarchy.parent_of(agent)
    }

    /// Returns the nearest strict opaque ancestor ("chamber") of `agent`, or `None` at the top level.
    #[must_use]
    pub fn chamber_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
    {
        self.hierarchy.chamber_of(agent)
    }

    /// Returns the set of opaque superagents.
    #[must_use]
    pub const fn opaque_superagents(&self) -> &BTreeSet<A> {
        &self.hierarchy.opaque_superagents
    }

    /// Returns all registered promises indexed by identifier.
    #[must_use]
    pub const fn promises(&self) -> &PromiseMap<A, P, D, R> {
        &self.promises
    }

    /// Returns a reference to the underlying [`BodyAlgebra`].
    #[must_use]
    pub const fn algebra(&self) -> &D {
        &self.algebra
    }

    /// Returns `true` if `ancestor` strictly contains `node` in the superagent hierarchy.
    #[must_use]
    pub fn is_strict_ancestor<Q: ?Sized + Ord>(&self, ancestor: &Q, node: &Q) -> bool
    where
        A: Borrow<Q>,
    {
        self.hierarchy.is_strict_ancestor(ancestor, node)
    }

    /// Returns `superagent` together with all strict descendants contained within it.
    #[must_use]
    pub fn members_of<Q: ?Sized + Ord>(&self, superagent: &Q) -> BTreeSet<A>
    where
        A: Borrow<Q>,
    {
        self.hierarchy.members_of(superagent)
    }

    /// Information Completeness check (`arXiv:1505.01716v1` Def. L475, `arXiv:2606.08552v1` L671):
    /// flags any conditional or value-derived promise whose target agent lies outside
    /// the witness observability scope of one of its own surface dependencies.
    ///
    /// Interior sub-agent dependencies (and invalid foreign references caught by `lint()`)
    /// are intentionally exempt so opaque encapsulation (Law II) is respected without noisy cascades.
    #[must_use]
    pub fn check_complete_information(&self) -> Vec<IncompleteInfoWarning<A, P>> {
        fn collect_cond_obs<P: Ord + Clone>(c: &Cond<P>, out: &mut BTreeSet<P>) {
            match c {
                Cond::Count(_, os) => {
                    for o in os {
                        out.insert(o.target_id().clone());
                    }
                }
                Cond::AtLeast(_, cs) => {
                    for x in cs {
                        collect_cond_obs(x, out);
                    }
                }
                Cond::Not(x) => collect_cond_obs(x, out),
            }
        }

        let mut warnings = Vec::new();
        for pr in self.promises.values() {
            let mut dep_ids = BTreeSet::new();
            match &pr.body {
                Body::Offer(Spec::Fixed(_)) | Body::Use(Spec::Fixed(_)) => continue,
                Body::Offer(Spec::Conditional { cond, .. })
                | Body::Use(Spec::Conditional { cond, .. }) => {
                    collect_cond_obs(cond, &mut dep_ids);
                }
                Body::Offer(Spec::Derived { obs, .. }) | Body::Use(Spec::Derived { obs, .. }) => {
                    for o in obs {
                        dep_ids.insert(o.target_id().clone());
                    }
                }
            }
            for dep_id in dep_ids {
                if let Some(pdep) = self.promises.get(&dep_id)
                    && pdep.promiser == pr.promiser
                {
                    for a in &self.hierarchy.agents {
                        if pr.target.contains(a) && !pdep.in_scope(a) {
                            warnings.push(IncompleteInfoWarning {
                                conditional_promise: pr.id.clone(),
                                dependency: dep_id.clone(),
                                blind_target: a.clone(),
                            });
                        }
                    }
                }
            }
        }
        warnings
    }
}

impl<A, P, D, R> PromiseSystem<A, P, D, R>
where
    A: Ord + Clone,
    P: Ord + Clone,
    D: DeriveAlgebra<A, P, R>,
{
    fn may_bind_with_chambers(
        &self,
        chambers: &BTreeMap<&A, Option<&A>>,
        po: &Promise<A, P, D::Offer, D::Use, R>,
        pu: &Promise<A, P, D::Offer, D::Use, R>,
    ) -> bool {
        let ca = chambers.get(&po.promiser).copied().flatten();
        let cb = chambers.get(&pu.promiser).copied().flatten();
        let no_wall = ca == cb || ca == Some(&pu.promiser) || cb == Some(&po.promiser);
        if !(po.is_offer()
            && pu.is_use()
            && po.target.contains(&pu.promiser)
            && po.in_scope(&pu.promiser)
            && pu.target.contains(&po.promiser)
            && no_wall)
        {
            return false;
        }
        match (&po.body, &pu.body) {
            (
                Body::Offer(Spec::Fixed(ob) | Spec::Conditional { value: ob, .. }),
                Body::Use(Spec::Fixed(ub) | Spec::Conditional { value: ub, .. }),
            ) => self.algebra.overlap(ob, ub).is_some(),
            (Body::Offer(os), Body::Use(us)) => self.algebra.may_overlap(os.as_ref(), us.as_ref()),
            _ => false,
        }
    }

    pub(crate) fn build_compat_index(&self) -> CompatIndex<P> {
        let chambers = self.hierarchy.chamber_map();
        let mut visible_partners: BTreeMap<P, Vec<P>> = BTreeMap::new();
        let mut uses_for_offer: BTreeMap<P, Vec<P>> = BTreeMap::new();

        for po in self.promises.values() {
            if !po.is_offer() {
                continue;
            }
            for pu in self.promises.values() {
                if !pu.is_use() {
                    continue;
                }
                if self.may_bind_with_chambers(&chambers, po, pu) {
                    // For a `Use` promise `pu`, `po.in_scope(&pu.promiser)` already holds in `may_bind`.
                    visible_partners
                        .entry(pu.id.clone())
                        .or_default()
                        .push(po.id.clone());
                    uses_for_offer
                        .entry(po.id.clone())
                        .or_default()
                        .push(pu.id.clone());
                    // For an `Offer` promise `po`, `pu` is visible iff `pu.in_scope(&po.promiser)`.
                    if pu.in_scope(&po.promiser) {
                        visible_partners
                            .entry(po.id.clone())
                            .or_default()
                            .push(pu.id.clone());
                    }
                }
            }
        }

        CompatIndex {
            visible_partners,
            uses_for_offer,
        }
    }

    fn max_obs_count(&self, compat: &CompatIndex<P>, me: &A, o: &Obs<P>) -> usize {
        match o {
            Obs::Promise(q) => self.promises.get(q).map_or(0, |pq| {
                usize::from(self.hierarchy.in_boundary(me, &pq.promiser))
            }),
            Obs::Bindings(q) => self.promises.get(q).map_or(0, |pq| {
                if &pq.promiser == me {
                    compat.visible_partners.get(q).map_or(0, Vec::len)
                } else {
                    0
                }
            }),
        }
    }

    fn max_obs_sum(&self, compat: &CompatIndex<P>, me: &A, os: &[Obs<P>]) -> usize {
        os.iter().fold(0usize, |acc, o| {
            acc.saturating_add(self.max_obs_count(compat, me, o))
        })
    }

    pub(crate) fn collect_obs_deps(
        &self,
        compat: &CompatIndex<P>,
        me: &A,
        strict: bool,
        o: &Obs<P>,
        out: &mut Vec<(P, bool)>,
    ) {
        match o {
            Obs::Promise(q) => {
                if self
                    .promises
                    .get(q)
                    .is_some_and(|pq| self.hierarchy.in_boundary(me, &pq.promiser))
                {
                    out.push((q.clone(), strict));
                }
            }
            Obs::Bindings(q) => {
                if self.promises.get(q).is_some_and(|pq| &pq.promiser == me) {
                    out.push((q.clone(), strict));
                    if let Some(partners) = compat.visible_partners.get(q) {
                        for pid in partners {
                            out.push((pid.clone(), strict));
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn collect_cond_deps(
        &self,
        compat: &CompatIndex<P>,
        me: &A,
        neg: bool,
        cond: &Cond<P>,
        out: &mut Vec<(P, bool)>,
    ) {
        match cond {
            Cond::Count(k, os) => {
                if *k == 0 || *k > self.max_obs_sum(compat, me, os) {
                    return;
                }
                for o in os {
                    self.collect_obs_deps(compat, me, neg, o, out);
                }
            }
            Cond::AtLeast(k, cs) => {
                if *k == 0 || *k > cs.len() {
                    return;
                }
                for c in cs {
                    self.collect_cond_deps(compat, me, neg, c, out);
                }
            }
            Cond::Not(c) => self.collect_cond_deps(compat, me, !neg, c, out),
        }
    }

    pub(crate) fn collect_promise_deps(
        &self,
        compat: &CompatIndex<P>,
        pr: &Promise<A, P, D::Offer, D::Use, R>,
        out: &mut Vec<(P, bool)>,
    ) {
        match &pr.body {
            Body::Offer(Spec::Fixed(_)) | Body::Use(Spec::Fixed(_)) => {}
            Body::Offer(Spec::Conditional { cond, .. })
            | Body::Use(Spec::Conditional { cond, .. }) => {
                self.collect_cond_deps(compat, &pr.promiser, false, cond, out);
            }
            Body::Offer(Spec::Derived { obs, .. }) | Body::Use(Spec::Derived { obs, .. }) => {
                for o in obs {
                    self.collect_obs_deps(compat, &pr.promiser, true, o, out);
                }
            }
        }
    }

    /// Static diagnostic pass checking every condition formula, value-derivation
    /// observation, and explicit target for dangling references, boundary/ownership
    /// violations, opaque-wall-blocked references, permanently unsatisfiable counts,
    /// unregistered explicit target agents, and incomplete promise information.
    #[must_use]
    pub fn lint(&self) -> Vec<ConditionWarning<A, P>> {
        let compat = self.build_compat_index();
        let mut out = Vec::new();
        for pr in self.promises.values() {
            if let AgentSet::Set(targets) = &pr.target {
                for t in targets {
                    if !self.hierarchy.agents.contains(t) {
                        out.push(ConditionWarning::UnknownTargetAgent {
                            promise: pr.id.clone(),
                            target: t.clone(),
                        });
                    }
                }
            }
            match &pr.body {
                Body::Offer(Spec::Fixed(_)) | Body::Use(Spec::Fixed(_)) => {}
                Body::Offer(Spec::Conditional { cond, .. })
                | Body::Use(Spec::Conditional { cond, .. }) => {
                    self.lint_cond(&compat, &pr.id, &pr.promiser, cond, &mut out);
                }
                Body::Offer(Spec::Derived { obs, .. }) | Body::Use(Spec::Derived { obs, .. }) => {
                    for o in obs {
                        let _ = self.lint_obs_entry(&pr.id, &pr.promiser, o, &mut out);
                    }
                }
            }
        }
        for w in self.check_complete_information() {
            out.push(ConditionWarning::IncompleteInformation(w));
        }
        out
    }

    fn lint_cond(
        &self,
        compat: &CompatIndex<P>,
        pid: &P,
        promiser: &A,
        cond: &Cond<P>,
        out: &mut Vec<ConditionWarning<A, P>>,
    ) {
        match cond {
            Cond::Count(k, os) => {
                let mut all_valid = true;
                for o in os {
                    if !self.lint_obs_entry(pid, promiser, o, out) {
                        all_valid = false;
                    }
                }
                if all_valid {
                    let max_possible = self.max_obs_sum(compat, promiser, os);
                    if *k > max_possible {
                        out.push(ConditionWarning::UnsatisfiableMinCount {
                            promise: pid.clone(),
                            required: *k,
                            max_possible,
                        });
                    }
                }
            }
            Cond::AtLeast(k, cs) => {
                if *k > cs.len() {
                    out.push(ConditionWarning::UnsatisfiableMinCount {
                        promise: pid.clone(),
                        required: *k,
                        max_possible: cs.len(),
                    });
                }
                for c in cs {
                    self.lint_cond(compat, pid, promiser, c, out);
                }
            }
            Cond::Not(c) => self.lint_cond(compat, pid, promiser, c, out),
        }
    }

    fn lint_obs_entry(
        &self,
        pid: &P,
        promiser: &A,
        o: &Obs<P>,
        out: &mut Vec<ConditionWarning<A, P>>,
    ) -> bool {
        match o {
            Obs::Promise(q) => match self.promises.get(q) {
                None => {
                    out.push(ConditionWarning::DanglingRef {
                        promise: pid.clone(),
                        referenced: q.clone(),
                    });
                    false
                }
                Some(pq) if &pq.promiser == promiser => true,
                Some(pq) if !self.hierarchy.is_strict_ancestor(promiser, &pq.promiser) => {
                    out.push(ConditionWarning::OutsideBoundary {
                        promise: pid.clone(),
                        referenced: q.clone(),
                        promiser: promiser.clone(),
                        actual_promiser: pq.promiser.clone(),
                    });
                    false
                }
                Some(pq) if !self.hierarchy.no_opaque_wall(promiser, &pq.promiser) => {
                    out.push(ConditionWarning::OpaqueWallBlocked {
                        promise: pid.clone(),
                        referenced: q.clone(),
                        superagent: promiser.clone(),
                        target_promiser: pq.promiser.clone(),
                    });
                    false
                }
                Some(_) => true,
            },
            Obs::Bindings(q) => match self.promises.get(q) {
                None => {
                    out.push(ConditionWarning::DanglingRef {
                        promise: pid.clone(),
                        referenced: q.clone(),
                    });
                    false
                }
                Some(pq) if &pq.promiser != promiser => {
                    out.push(ConditionWarning::NotOwnPromise {
                        promise: pid.clone(),
                        referenced: q.clone(),
                        expected: promiser.clone(),
                        actual: pq.promiser.clone(),
                    });
                    false
                }
                Some(_) => true,
            },
        }
    }
}
