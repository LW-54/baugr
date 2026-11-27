//! Kosaraju SCC stratification and observer-local stratified fixed-point quenching
//! over unified 3-variant specifications (`Spec::Fixed`, `Spec::Conditional`, `Spec::Derived`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

use super::cond::{Cond, Obs};
use super::system::{CompatIndex, PromiseSystem};
use super::{
    AlgebraBody, Binding, Body, DeriveAlgebra, EvalError, LocalView, ObservedBinding, Promise,
    Resolved, Spec,
};

impl<A, P, D, R> PromiseSystem<A, P, D, R>
where
    A: Ord + Clone,
    P: Ord + Clone,
    D: DeriveAlgebra<A, P, R>,
{
    /// Computes a minimal valid stratification rank per promise via Kosaraju SCC decomposition.
    ///
    /// Positive `Cond` dependencies satisfy `rank(dep) <= rank(p)`; negated `Cond`
    /// dependencies and all `Spec::Derived` `Obs` dependencies satisfy `rank(dep) < rank(p)`.
    /// By Lean 4 theorem `stratification_independent` (Apt–Blair–Walker), any valid
    /// stratification yields the exact same resolved value state.
    ///
    /// # Errors
    /// Returns [`EvalError::UnstratifiableCycle`] if any strongly connected component
    /// contains a negated condition edge or value-derivation `Obs` edge.
    pub fn stratify(&self) -> Result<BTreeMap<P, usize>, EvalError<P>> {
        let compat = self.build_compat_index();
        self.stratify_with(&compat)
    }

    pub(crate) fn stratify_with(
        &self,
        compat: &CompatIndex<P>,
    ) -> Result<BTreeMap<P, usize>, EvalError<P>> {
        let mut deps: BTreeMap<P, Vec<(P, bool)>> = BTreeMap::new();
        for (pid, pr) in &self.promises {
            let mut d = Vec::new();
            self.collect_promise_deps(compat, pr, &mut d);
            deps.insert(pid.clone(), d);
        }

        let ids: Vec<P> = self.promises.keys().cloned().collect();
        let mut adj: BTreeMap<P, BTreeSet<P>> = BTreeMap::new();
        let mut rev: BTreeMap<P, BTreeSet<P>> = BTreeMap::new();
        for id in &ids {
            adj.entry(id.clone()).or_default();
            rev.entry(id.clone()).or_default();
        }
        for (p, ds) in &deps {
            for (d, _) in ds {
                if self.promises.contains_key(d) {
                    adj.entry(d.clone()).or_default().insert(p.clone());
                    rev.entry(p.clone()).or_default().insert(d.clone());
                }
            }
        }

        let mut visited = BTreeSet::new();
        let mut order = Vec::with_capacity(ids.len());
        for id in &ids {
            dfs_postorder(id, &adj, &mut visited, &mut order);
        }

        let mut comp_of: BTreeMap<P, usize> = BTreeMap::new();
        let mut comps: Vec<BTreeSet<P>> = Vec::new();
        for u in order.into_iter().rev() {
            if !comp_of.contains_key(&u) {
                let cid = comps.len();
                let mut members = BTreeSet::new();
                dfs_component(&u, cid, &rev, &mut comp_of, &mut members);
                comps.push(members);
            }
        }

        for (p, ds) in &deps {
            let Some(&cp) = comp_of.get(p) else {
                continue;
            };
            for (d, is_strict) in ds {
                if *is_strict
                    && let Some(&cd) = comp_of.get(d)
                    && cp == cd
                    && let Some(scc) = comps.get(cp)
                {
                    return Err(EvalError::UnstratifiableCycle(scc.clone()));
                }
            }
        }

        let mut comp_rank = vec![0usize; comps.len()];
        for (cid, members) in comps.iter().enumerate() {
            let mut r = 0usize;
            for p in members {
                if let Some(ds) = deps.get(p) {
                    for (d, is_strict) in ds {
                        if let Some(&cd) = comp_of.get(d)
                            && cd != cid
                            && let Some(&prev_rank) = comp_rank.get(cd)
                        {
                            let need = if *is_strict {
                                prev_rank.saturating_add(1)
                            } else {
                                prev_rank
                            };
                            if need > r {
                                r = need;
                            }
                        }
                    }
                }
            }
            if let Some(slot) = comp_rank.get_mut(cid) {
                *slot = r;
            }
        }

        let mut strata = BTreeMap::new();
        for (p, cid) in comp_of {
            let rank = comp_rank.get(cid).copied().unwrap_or(0);
            strata.insert(p, rank);
        }
        Ok(strata)
    }

    fn partner_overlap(
        &self,
        bodies: &BTreeMap<P, Body<D::Offer, D::Use>>,
        pq: &Promise<A, P, D::Offer, D::Use, R>,
        partner_id: &P,
    ) -> Option<D::Overlap> {
        if pq.is_offer() {
            match (bodies.get(&pq.id), bodies.get(partner_id)) {
                (Some(Body::Offer(ob)), Some(Body::Use(ub))) => self.algebra.overlap(ob, ub),
                _ => None,
            }
        } else {
            match (bodies.get(partner_id), bodies.get(&pq.id)) {
                (Some(Body::Offer(ob)), Some(Body::Use(ub))) => self.algebra.overlap(ob, ub),
                _ => None,
            }
        }
    }

    fn eval_obs_count<F>(
        &self,
        compat: &CompatIndex<P>,
        alpha: &F,
        bodies: &BTreeMap<P, Body<D::Offer, D::Use>>,
        me: &A,
        obs: &Obs<P>,
    ) -> usize
    where
        F: Fn(&A, &P) -> bool,
    {
        match obs {
            Obs::Promise(q) => usize::from(self.promises.get(q).is_some_and(|pq| {
                self.hierarchy.in_boundary(me, &pq.promiser)
                    && bodies.contains_key(q)
                    && alpha(me, q)
            })),
            Obs::Bindings(q) => {
                let Some(pq) = self.promises.get(q) else {
                    return 0;
                };
                if &pq.promiser != me || !bodies.contains_key(q) || !alpha(me, q) {
                    return 0;
                }
                compat.visible_partners.get(q).map_or(0, |partners| {
                    partners
                        .iter()
                        .filter(|pid| {
                            self.partner_overlap(bodies, pq, pid).is_some() && alpha(me, pid)
                        })
                        .count()
                })
            }
        }
    }

    fn eval_cond<F>(
        &self,
        compat: &CompatIndex<P>,
        alpha: &F,
        bodies: &BTreeMap<P, Body<D::Offer, D::Use>>,
        me: &A,
        cond: &Cond<P>,
    ) -> bool
    where
        F: Fn(&A, &P) -> bool,
    {
        match cond {
            Cond::Count(k, os) => {
                let sum = os.iter().fold(0usize, |acc, o| {
                    acc.saturating_add(self.eval_obs_count(compat, alpha, bodies, me, o))
                });
                sum >= *k
            }
            Cond::AtLeast(k, cs) => {
                cs.iter()
                    .filter(|c| self.eval_cond(compat, alpha, bodies, me, c))
                    .count()
                    >= *k
            }
            Cond::Not(c) => !self.eval_cond(compat, alpha, bodies, me, c),
        }
    }

    fn build_local_view<'a, F>(
        &'a self,
        compat: &CompatIndex<P>,
        alpha: &F,
        bodies: &'a BTreeMap<P, Body<D::Offer, D::Use>>,
        me: &A,
        obs: &'a BTreeSet<Obs<P>>,
    ) -> LocalView<'a, A, P, D>
    where
        F: Fn(&A, &P) -> bool,
    {
        let mut promises = Vec::new();
        let mut bindings = Vec::new();

        for o in obs {
            match o {
                Obs::Promise(q) => {
                    if let (Some(pq), Some(b)) = (self.promises.get(q), bodies.get(q))
                        && self.hierarchy.in_boundary(me, &pq.promiser)
                        && alpha(me, q)
                    {
                        promises.push((&pq.id, &pq.promiser, b));
                    }
                }
                Obs::Bindings(q) => {
                    if let Some(pq) = self.promises.get(q)
                        && &pq.promiser == me
                        && bodies.contains_key(q)
                        && alpha(me, q)
                        && let Some(partners) = compat.visible_partners.get(q)
                    {
                        for pid in partners {
                            if alpha(me, pid)
                                && let (Some(px), Some(pb)) =
                                    (self.promises.get(pid), bodies.get(pid))
                                && let Some(ov) = self.partner_overlap(bodies, pq, pid)
                            {
                                bindings.push(ObservedBinding {
                                    own_id: &pq.id,
                                    partner_id: &px.id,
                                    partner_agent: &px.promiser,
                                    partner_body: pb,
                                    overlap: ov,
                                });
                            }
                        }
                    }
                }
            }
        }

        LocalView { promises, bindings }
    }
}

impl<A, P, D, R> PromiseSystem<A, P, D, R>
where
    A: Ord + Clone,
    P: Ord + Clone,
    D: DeriveAlgebra<A, P, R>,
    D::Offer: Clone,
    D::Use: Clone,
{
    /// Resolves quenched promise bodies and active bindings under observer-local
    /// assessment `alpha(observer, promise_id)` (`arXiv:2606.08552v1` L1070).
    ///
    /// # Errors
    /// Returns [`EvalError::UnstratifiableCycle`] if the system cannot be stratified.
    pub fn resolve<F>(&self, alpha: F) -> Result<Resolved<A, P, D>, EvalError<P>>
    where
        F: Fn(&A, &P) -> bool,
    {
        let compat = self.build_compat_index();
        let strata = self.stratify_with(&compat)?;
        let max_s = strata.values().copied().max().unwrap_or(0);
        let mut bodies: BTreeMap<P, Body<D::Offer, D::Use>> = BTreeMap::new();

        for s in 0..=max_s {
            let mut cond_ids: Vec<P> = Vec::new();
            let mut deferred: Vec<(P, AlgebraBody<D>)> = Vec::new();

            // `Fixed` and `Derived` depend strictly on frozen lower strata `< s`: evaluate ONCE
            // against pure `< s` `bodies`, bypassing the Jacobi fixed-point loop completely.
            for (pid, &rank) in &strata {
                if rank != s {
                    continue;
                }
                let Some(pr) = self.promises.get(pid) else {
                    continue;
                };
                match &pr.body {
                    Body::Offer(Spec::Fixed(v)) => {
                        deferred.push((pid.clone(), Body::Offer(v.clone())));
                    }
                    Body::Use(Spec::Fixed(v)) => {
                        deferred.push((pid.clone(), Body::Use(v.clone())));
                    }
                    Body::Offer(Spec::Derived { obs, rule }) => {
                        let view =
                            self.build_local_view(&compat, &alpha, &bodies, &pr.promiser, obs);
                        if let Some(v) = self.algebra.derive_offer(rule, &view) {
                            deferred.push((pid.clone(), Body::Offer(v)));
                        }
                    }
                    Body::Use(Spec::Derived { obs, rule }) => {
                        let view =
                            self.build_local_view(&compat, &alpha, &bodies, &pr.promiser, obs);
                        if let Some(v) = self.algebra.derive_use(rule, &view) {
                            deferred.push((pid.clone(), Body::Use(v)));
                        }
                    }
                    Body::Offer(Spec::Conditional { .. }) | Body::Use(Spec::Conditional { .. }) => {
                        cond_ids.push(pid.clone());
                    }
                }
            }
            for (pid, body) in deferred {
                bodies.insert(pid, body);
            }

            if !cond_ids.is_empty() {
                self.converge_conditionals(&compat, &alpha, &cond_ids, &mut bodies);
            }
        }

        let bindings = self.collect_active_bindings(&compat, &alpha, &bodies);
        Ok(Resolved {
            bodies,
            bindings,
            strata,
        })
    }

    fn converge_conditionals<F>(
        &self,
        compat: &CompatIndex<P>,
        alpha: &F,
        cond_ids: &[P],
        bodies: &mut BTreeMap<P, AlgebraBody<D>>,
    ) where
        F: Fn(&A, &P) -> bool,
    {
        loop {
            let mut to_insert = Vec::new();
            let mut to_remove = Vec::new();
            for pid in cond_ids {
                let Some(pr) = self.promises.get(pid) else {
                    continue;
                };
                let active = pr
                    .cond()
                    .is_some_and(|c| self.eval_cond(compat, alpha, bodies, &pr.promiser, c));
                let was_active = bodies.contains_key(pid);
                if active && !was_active {
                    to_insert.push(pid.clone());
                } else if !active && was_active {
                    to_remove.push(pid.clone());
                }
            }
            if to_insert.is_empty() && to_remove.is_empty() {
                break;
            }
            for pid in to_insert {
                if let Some(pr) = self.promises.get(&pid) {
                    match &pr.body {
                        Body::Offer(Spec::Conditional { value, .. }) => {
                            bodies.insert(pid, Body::Offer(value.clone()));
                        }
                        Body::Use(Spec::Conditional { value, .. }) => {
                            bodies.insert(pid, Body::Use(value.clone()));
                        }
                        _ => {}
                    }
                }
            }
            for pid in to_remove {
                bodies.remove(&pid);
            }
        }
    }

    fn collect_active_bindings<F>(
        &self,
        compat: &CompatIndex<P>,
        alpha: &F,
        bodies: &BTreeMap<P, AlgebraBody<D>>,
    ) -> Vec<Binding<A, P, D::Overlap>>
    where
        F: Fn(&A, &P) -> bool,
    {
        let mut bindings = Vec::new();
        for po in self.promises.values() {
            if !po.is_offer() {
                continue;
            }
            let Some(Body::Offer(ob)) = bodies.get(&po.id) else {
                continue;
            };
            let Some(use_ids) = compat.uses_for_offer.get(&po.id) else {
                continue;
            };
            for uid in use_ids {
                let Some(Body::Use(ub)) = bodies.get(uid) else {
                    continue;
                };
                let Some(pu) = self.promises.get(uid) else {
                    continue;
                };
                if alpha(&pu.promiser, &po.id)
                    && alpha(&pu.promiser, &pu.id)
                    && let Some(ov) = self.algebra.overlap(ob, ub)
                {
                    bindings.push(Binding {
                        offer_id: po.id.clone(),
                        use_id: pu.id.clone(),
                        promiser: po.promiser.clone(),
                        consumer: pu.promiser.clone(),
                        overlap: ov,
                    });
                }
            }
        }
        bindings
    }

    /// Static compile-time resolution under uniform optimistic assessment `α ≡ true`.
    ///
    /// # Errors
    /// Returns [`EvalError::UnstratifiableCycle`] if the system cannot be stratified.
    pub fn resolve_optimistic(&self) -> Result<Resolved<A, P, D>, EvalError<P>> {
        self.resolve(|_, _| true)
    }
}

fn dfs_postorder<P: Ord + Clone>(
    start: &P,
    adj: &BTreeMap<P, BTreeSet<P>>,
    visited: &mut BTreeSet<P>,
    order: &mut Vec<P>,
) {
    if !visited.insert(start.clone()) {
        return;
    }
    let mut stack: Vec<(P, Vec<P>)> = Vec::new();
    let neighbors = adj
        .get(start)
        .map(|s| s.iter().cloned().collect())
        .unwrap_or_default();
    stack.push((start.clone(), neighbors));

    while let Some((node, mut rem)) = stack.pop() {
        if let Some(next) = rem.pop() {
            stack.push((node, rem));
            if visited.insert(next.clone()) {
                let ns = adj
                    .get(&next)
                    .map(|s| s.iter().cloned().collect())
                    .unwrap_or_default();
                stack.push((next, ns));
            }
        } else {
            order.push(node);
        }
    }
}

fn dfs_component<P: Ord + Clone>(
    start: &P,
    cid: usize,
    rev: &BTreeMap<P, BTreeSet<P>>,
    comp_of: &mut BTreeMap<P, usize>,
    members: &mut BTreeSet<P>,
) {
    let mut stack = vec![start.clone()];
    while let Some(u) = stack.pop() {
        if comp_of.contains_key(&u) {
            continue;
        }
        comp_of.insert(u.clone(), cid);
        members.insert(u.clone());
        if let Some(ns) = rev.get(&u) {
            for v in ns {
                if !comp_of.contains_key(v) {
                    stack.push(v.clone());
                }
            }
        }
    }
}
