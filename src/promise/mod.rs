//! Pure Minimal Promise Theory Core (`baugr` v0.6, F1 Acyclic Stratified).
//!
//! Centered directly on [`Promise`], [`Polarity`] (`+` / `-`), plain [`BTreeSet`]
//! target & visibility scopes, generic subjective assessments `α(observer, promise) -> V`,
//! one uniform visibility rule (`in_scope && no_opaque_wall`), and single-pass
//! topological resolution over [`PromiseGraph`].
//!
//! Derived from Bergstra & Burgess (`arXiv:0810.3294v5`, `1401.3381v1`, `1505.01716v1`,
//! `2606.08552v1`) and mirrored 1:1 by `lean/Baugr/Promise.lean`.

mod containment;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::fmt;

use containment::Containment;
pub use containment::ContainmentError;

/// Algebraic promise polarity (`arXiv:1401.3381v1`):
/// - [`Polarity::Plus`] (`+`): offer / provide / emit a behavior or proposal.
/// - [`Polarity::Minus`] (`-`): accept / rely upon / use a behavior or proposal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Polarity {
    /// `+`: donor / offer promise.
    Plus,
    /// `-`: receptor / acceptance promise.
    Minus,
}

impl fmt::Display for Polarity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plus => f.write_str("+"),
            Self::Minus => f.write_str("-"),
        }
    }
}

/// Core Promise Theory trait (`arXiv:0810.3294v5`, `1401.3381v1`, `2606.08552v1`).
///
/// Every promise carries its autonomous `promiser`, algebraic `polarity` (`+`/`-`),
/// intended recipients `target` (who can act on it), visibility `scope` (who can observe it),
/// voluntary observation filter `observes`, and pure evaluation function `eval`.
///
/// No external `id` field, no central `BodyAlgebra`, and no boolean-only restriction on
/// `Assessment` are imposed by the kernel.
pub trait Promise: Ord + Clone {
    /// Autonomous agent type.
    type Agent: Ord + Clone;
    /// Resolved body type emitted when this promise is active (`Some(body)`).
    type Body;
    /// Subjective observer assessment type returned by `α(observer, promise)`.
    type Assessment;

    /// Autonomous agent making this promise.
    fn promiser(&self) -> &Self::Agent;

    /// Algebraic polarity (`+` offer or `-` acceptance).
    fn polarity(&self) -> Polarity;

    /// Intended recipients addressed by this promise (who can act on it).
    fn target(&self) -> &BTreeSet<Self::Agent>;

    /// Visibility scope `σ` (who can observe this promise; `promiser` always observes its own).
    fn scope(&self) -> &BTreeSet<Self::Agent>;

    /// Declares whether `self` voluntarily observes `other` (called only when `other` is
    /// visible to `self.promiser()` under `scope` and opaque chamber boundaries).
    fn observes(&self, other: &Self) -> bool {
        let _ = other;
        false
    }

    /// Evaluates `self` from its observed promises: `(other_promise, resolved_body, α(promiser, other))`.
    ///
    /// Returning `Some(body)` resolves `self` as active with `body`; returning `None` leaves
    /// `self` inactive / unquenched.
    #[allow(clippy::type_complexity)]
    fn eval(
        &self,
        observed: &[(&Self, Option<&Self::Body>, Self::Assessment)],
    ) -> Option<Self::Body>;
}

/// Error returned when a [`PromiseGraph`]'s observation dependencies contain a causal cycle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleError<P> {
    /// Promises that could not be topologically ordered due to a causal cycle.
    pub cycle: BTreeSet<P>,
}

impl<P: fmt::Debug> fmt::Display for CycleError<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "causal dependency cycle over {:?}", self.cycle)
    }
}

impl<P: fmt::Debug> core::error::Error for CycleError<P> {}

/// Static structural diagnostic emitted by [`PromiseGraph::lint`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Diagnostic<A, P> {
    /// A promise targets an agent that is neither its promiser nor in its visibility `scope`.
    TargetOutsideScope {
        /// Promise with an unobservable target.
        promise: P,
        /// Target agent omitted from `scope`.
        target: A,
    },
    /// A promise targets an agent separated from its promiser by an opaque superagent wall.
    TargetBehindOpaqueWall {
        /// Promise attempting to address across an opaque wall.
        promise: P,
        /// Unreachable target agent.
        target: A,
    },
    /// A promise's `target` or `scope` references an agent not registered in the graph.
    UnknownAgent {
        /// Promise containing the unregistered agent reference.
        promise: P,
        /// Unregistered agent.
        agent: A,
    },
    /// Complete Information warning (`arXiv:1505.01716v1` Def. L475):
    /// a promise depends on another promise made by the same promiser, and one of its
    /// targets cannot observe that surface dependency.
    IncompleteInformation {
        /// Dependent promise with incomplete information.
        promise: P,
        /// Surface dependency owned by the same promiser.
        dependency: P,
        /// Target agent unable to observe `dependency`.
        blind_target: A,
    },
}

/// Resolved state of a [`PromiseGraph`] under a subjective observer-local assessment `α`.
pub struct Resolved<P: Promise> {
    /// Effective resolved body `Option<P::Body>` for every promise in the graph.
    pub bodies: BTreeMap<P, Option<P::Body>>,
    /// Assigned topological stratum rank per promise (`0` for root promises).
    pub strata: BTreeMap<P, usize>,
}

impl<P: Promise> Clone for Resolved<P>
where
    P::Body: Clone,
{
    fn clone(&self) -> Self {
        Self {
            bodies: self.bodies.clone(),
            strata: self.strata.clone(),
        }
    }
}

impl<P: Promise + fmt::Debug> fmt::Debug for Resolved<P>
where
    P::Body: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Resolved")
            .field("bodies", &self.bodies)
            .field("strata", &self.strata)
            .finish()
    }
}

impl<P: Promise> Resolved<P> {
    /// Returns the resolved body of `promise` if it evaluated to `Some(body)`.
    #[must_use]
    pub fn get(&self, promise: &P) -> Option<&P::Body> {
        self.bodies.get(promise).and_then(Option::as_ref)
    }

    /// Returns `true` if `promise` resolved to `Some(_)`.
    #[must_use]
    pub fn is_active(&self, promise: &P) -> bool {
        self.get(promise).is_some()
    }

    /// Iterates over all `(promise, resolved_body)` pairs owned by `agent`.
    pub fn by_agent<'a>(
        &'a self,
        agent: &'a P::Agent,
    ) -> impl Iterator<Item = (&'a P, Option<&'a P::Body>)> + 'a {
        self.bodies
            .iter()
            .filter(move |(p, _)| p.promiser() == agent)
            .map(|(p, b)| (p, b.as_ref()))
    }
}

/// Complete Promise Graph (`arXiv:0810.3294v5`): autonomous agents, spatial containment
/// with opaque boundaries, and voluntary promises implementing [`Promise`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PromiseGraph<P: Promise> {
    containment: Containment<P::Agent>,
    promises: BTreeSet<P>,
}

impl<P: Promise> Default for PromiseGraph<P> {
    fn default() -> Self {
        Self::new()
    }
}

impl<P: Promise> PromiseGraph<P> {
    /// Creates an empty promise graph.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            containment: Containment::new(),
            promises: BTreeSet::new(),
        }
    }

    /// Registers an autonomous agent.
    pub fn add_agent(&mut self, agent: P::Agent) {
        self.containment.add_agent(agent);
    }

    /// Sets whether `agent`'s boundary acts as an opaque event horizon (registering `agent`).
    pub fn set_opaque(&mut self, agent: P::Agent, opaque: bool) {
        self.containment.set_opaque(agent, opaque);
    }

    /// Places `child` inside containing superagent `superagent` (`superagent +Contains child`).
    ///
    /// # Errors
    /// Returns [`ContainmentError`] on self-containment, cycles, or conflicting reparenting.
    pub fn contain(
        &mut self,
        superagent: P::Agent,
        child: P::Agent,
    ) -> Result<(), ContainmentError<P::Agent>> {
        self.containment.contain(superagent, child)
    }

    /// Inserts a promise into the graph (also registering its promiser).
    ///
    /// Returns `true` if the promise was newly inserted.
    pub fn add_promise(&mut self, promise: P) -> bool {
        self.containment.add_agent(promise.promiser().clone());
        self.promises.insert(promise)
    }

    /// Merges another [`PromiseGraph`] into `self`, preserving containment invariants.
    ///
    /// # Errors
    /// Returns [`ContainmentError`] if merging containment edges causes a cycle or conflicting parent.
    pub fn merge(&mut self, other: Self) -> Result<(), ContainmentError<P::Agent>> {
        for a in other.containment.agents {
            self.containment.add_agent(a);
        }
        for a in other.containment.opaque {
            self.containment.set_opaque(a, true);
        }
        for (child, parent) in other.containment.parent {
            self.containment.contain(parent, child)?;
        }
        for p in other.promises {
            self.add_promise(p);
        }
        Ok(())
    }

    /// Returns all registered agents.
    #[must_use]
    pub const fn agents(&self) -> &BTreeSet<P::Agent> {
        &self.containment.agents
    }

    /// Returns the containment parent map (`child -> superagent`).
    #[must_use]
    pub const fn parents(&self) -> &BTreeMap<P::Agent, P::Agent> {
        &self.containment.parent
    }

    /// Returns the immediate containing superagent of `agent`, if any.
    #[must_use]
    pub fn parent_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&P::Agent>
    where
        P::Agent: Borrow<Q>,
    {
        self.containment.parent_of(agent)
    }

    /// Returns the nearest strict opaque ancestor ("chamber") of `agent`, or `None` at top level.
    #[must_use]
    pub fn chamber_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&P::Agent>
    where
        P::Agent: Borrow<Q>,
    {
        self.containment.chamber_of(agent)
    }

    /// Returns the set of opaque superagents.
    #[must_use]
    pub const fn opaque_agents(&self) -> &BTreeSet<P::Agent> {
        &self.containment.opaque
    }

    /// Returns all registered promises.
    #[must_use]
    pub const fn promises(&self) -> &BTreeSet<P> {
        &self.promises
    }

    /// Returns `true` if `ancestor` strictly contains `node`.
    #[must_use]
    pub fn is_strict_ancestor<Q: ?Sized + Ord>(&self, ancestor: &Q, node: &Q) -> bool
    where
        P::Agent: Borrow<Q>,
    {
        self.containment.is_strict_ancestor(ancestor, node)
    }

    /// Returns `superagent` together with all strict descendants contained within it.
    #[must_use]
    pub fn members_of<Q: ?Sized + Ord>(&self, superagent: &Q) -> BTreeSet<P::Agent>
    where
        P::Agent: Borrow<Q>,
    {
        self.containment.members_of(superagent)
    }

    /// Returns `true` if no opaque boundary separates `a` and `b`.
    #[must_use]
    pub fn no_opaque_wall(&self, a: &P::Agent, b: &P::Agent) -> bool {
        self.containment.no_opaque_wall(a, b)
    }

    /// Returns `true` if `observer` is in `promise`'s effective scope (`observer == promiser || observer ∈ scope`).
    #[must_use]
    pub fn in_scope(observer: &P::Agent, promise: &P) -> bool {
        observer == promise.promiser() || promise.scope().contains(observer)
    }

    /// Single uniform visibility law: `observer` can observe `promise` iff `observer` is in
    /// `promise`'s effective scope and no opaque wall separates `observer` from `promise.promiser()`.
    #[must_use]
    pub fn can_observe(&self, observer: &P::Agent, promise: &P) -> bool {
        Self::in_scope(observer, promise) && self.no_opaque_wall(observer, promise.promiser())
    }

    /// Exact static causal dependencies of `promise` (`can_observe(promiser, d) && promise.observes(d)`).
    #[must_use]
    pub fn deps_of<'a>(&'a self, promise: &P) -> Vec<&'a P> {
        self.promises
            .iter()
            .filter(|d| self.can_observe(promise.promiser(), d) && promise.observes(d))
            .collect()
    }

    /// Computes minimal strict topological strata via Kahn's algorithm (F1 acyclic semantics).
    ///
    /// Every observed dependency `d` of `p` satisfies `rank(d) < rank(p)`.
    /// By Lean 4 theorem `stratification_independent`, any valid stratification produces the
    /// exact same resolved state.
    ///
    /// # Errors
    /// Returns [`CycleError`] containing all promises participating in or blocked by a causal cycle.
    pub fn stratify(&self) -> Result<BTreeMap<P, usize>, CycleError<P>> {
        let mut in_deg: BTreeMap<&P, usize> = BTreeMap::new();
        let mut dependents: BTreeMap<&P, Vec<&P>> = BTreeMap::new();

        for p in &self.promises {
            let ds = self.deps_of(p);
            in_deg.insert(p, ds.len());
            for d in ds {
                dependents.entry(d).or_default().push(p);
            }
        }

        let mut queue: VecDeque<&P> = in_deg
            .iter()
            .filter_map(|(&p, &deg)| (deg == 0).then_some(p))
            .collect();
        let mut strata: BTreeMap<&P, usize> = BTreeMap::new();
        for &p in &queue {
            strata.insert(p, 0);
        }

        let mut processed = 0usize;
        while let Some(u) = queue.pop_front() {
            processed = processed.saturating_add(1);
            let u_rank = strata.get(u).copied().unwrap_or(0);
            if let Some(nexts) = dependents.get(u) {
                for &v in nexts {
                    let next_rank = u_rank.saturating_add(1);
                    let entry = strata.entry(v).or_insert(0);
                    if next_rank > *entry {
                        *entry = next_rank;
                    }
                    if let Some(deg) = in_deg.get_mut(v) {
                        *deg = deg.saturating_sub(1);
                        if *deg == 0 {
                            queue.push_back(v);
                        }
                    }
                }
            }
        }

        if processed < self.promises.len() {
            let cycle = in_deg
                .into_iter()
                .filter(|&(_, deg)| deg > 0)
                .map(|(p, _)| p.clone())
                .collect();
            return Err(CycleError { cycle });
        }

        Ok(strata.into_iter().map(|(p, r)| (p.clone(), r)).collect())
    }

    /// Resolves every promise in a single topological pass under subjective observer-local
    /// assessment `alpha(observer, promise) -> P::Assessment`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the observation dependency graph contains a cycle.
    #[allow(clippy::type_complexity)]
    pub fn resolve<F>(&self, alpha: F) -> Result<Resolved<P>, CycleError<P>>
    where
        F: Fn(&P::Agent, &P) -> P::Assessment,
    {
        let strata = self.stratify()?;
        let max_s = strata.values().copied().max().unwrap_or(0);
        let mut by_stratum: Vec<Vec<&P>> = alloc::vec![Vec::new(); max_s.saturating_add(1)];
        for p in &self.promises {
            if let Some(&r) = strata.get(p)
                && let Some(bucket) = by_stratum.get_mut(r)
            {
                bucket.push(p);
            }
        }

        let mut bodies: BTreeMap<P, Option<P::Body>> = BTreeMap::new();
        for bucket in by_stratum {
            for p in bucket {
                let ds = self.deps_of(p);
                let mut observed: Vec<(&P, Option<&P::Body>, P::Assessment)> =
                    Vec::with_capacity(ds.len());
                for d in ds {
                    let body = bodies.get(d).and_then(Option::as_ref);
                    let assessment = alpha(p.promiser(), d);
                    observed.push((d, body, assessment));
                }
                let res = p.eval(&observed);
                bodies.insert(p.clone(), res);
            }
        }

        Ok(Resolved { bodies, strata })
    }

    /// Static structural diagnostics checking targets, scopes, opaque walls, registered
    /// agents, and Bergstra–Burgess Complete Information.
    #[must_use]
    pub fn lint(&self) -> Vec<Diagnostic<P::Agent, P>> {
        let mut out = Vec::new();
        for p in &self.promises {
            let mut unknown_seen = BTreeSet::new();
            for t in p.target() {
                if !self.containment.agents.contains(t) && unknown_seen.insert(t) {
                    out.push(Diagnostic::UnknownAgent {
                        promise: p.clone(),
                        agent: t.clone(),
                    });
                }
                if !Self::in_scope(t, p) {
                    out.push(Diagnostic::TargetOutsideScope {
                        promise: p.clone(),
                        target: t.clone(),
                    });
                }
                if !self.no_opaque_wall(p.promiser(), t) {
                    out.push(Diagnostic::TargetBehindOpaqueWall {
                        promise: p.clone(),
                        target: t.clone(),
                    });
                }
            }
            for s in p.scope() {
                if !self.containment.agents.contains(s) && unknown_seen.insert(s) {
                    out.push(Diagnostic::UnknownAgent {
                        promise: p.clone(),
                        agent: s.clone(),
                    });
                }
            }
            for d in self.deps_of(p) {
                if d.promiser() == p.promiser() {
                    for t in p.target() {
                        if !self.can_observe(t, d) {
                            out.push(Diagnostic::IncompleteInformation {
                                promise: p.clone(),
                                dependency: d.clone(),
                                blind_target: t.clone(),
                            });
                        }
                    }
                }
            }
        }
        out
    }
}

impl<P> PromiseGraph<P>
where
    P: Promise<Assessment = bool>,
{
    /// Convenience static resolution under uniform optimistic boolean assessment `α ≡ true`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the observation dependency graph contains a cycle.
    pub fn resolve_optimistic(&self) -> Result<Resolved<P>, CycleError<P>> {
        self.resolve(|_, _| true)
    }
}
