//! Pure Minimal Promise Theory Core (`baugr` v0.8, F1 Acyclic Stratified).
//!
//! Centered directly on the concrete type [`Promise<A, B, V>`] — so every promise
//! is implemented independently with its own payload type `B` (zero monolithic
//! `PromiseKind` enum, zero monolithic domain `Body` enum, zero central `BodyAlgebra`)
//! — paired with [`Polarity`] (`+` / `-`), plain [`BTreeSet`] `target` (who can bind/act)
//! and `scope` (who can observe/assess), arbitrary observer-local assessments
//! `α(observer, promise) -> V`, uniform epistemic visibility (`can_observe = in_scope && no_opaque_wall`),
//! and the **Bilateral Promise Law** (`can_depend`): cross-agent causal dependency requires
//! either containment (`in_boundary`: own promise or visible superagent interior) or bilateral
//! opposite-polarity binding (`polarity != other.polarity && mutual target`).
//!
//! Derived from Bergstra & Burgess (`arXiv:0810.3294v5`, `1401.3381v1`, `1411.5563`,
//! `1505.01716v1`, `2606.08552v1`) and mirrored 1:1 by `lean/Baugr/Promise.lean`.

mod containment;

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::any::{Any, TypeId};
use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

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

static NEXT_PROMISE_ID: AtomicUsize = AtomicUsize::new(1);

/// Opaque identity of a [`Promise`], minted automatically on creation so promises
/// remain uniquely addressable across [`PromiseGraph::merge`] without manual IDs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PromiseId(usize);

impl PromiseId {
    fn fresh() -> Self {
        Self(NEXT_PROMISE_ID.fetch_add(1, AtomicOrdering::Relaxed))
    }
}

/// Compile-time typed handle to a [`Promise<A, B, V>`] with payload type `B`.
///
/// Retrieving a resolved body via [`Resolved::get`] returns `Option<&B>` directly
/// without manual downcasting.
pub struct PromiseHandle<B> {
    id: PromiseId,
    _body: PhantomData<fn() -> B>,
}

impl<B> PromiseHandle<B> {
    /// Returns the underlying untyped [`PromiseId`].
    #[must_use]
    pub const fn id(&self) -> PromiseId {
        self.id
    }
}

impl<B> Clone for PromiseHandle<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B> Copy for PromiseHandle<B> {}

impl<B> fmt::Debug for PromiseHandle<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PromiseHandle").field(&self.id).finish()
    }
}

impl<B> PartialEq for PromiseHandle<B> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl<B> Eq for PromiseHandle<B> {}

impl<B> PartialOrd for PromiseHandle<B> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<B> Ord for PromiseHandle<B> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.id.cmp(&other.id)
    }
}

impl<B> Hash for PromiseHandle<B> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl<B> From<PromiseHandle<B>> for PromiseId {
    fn from(handle: PromiseHandle<B>) -> Self {
        handle.id
    }
}

impl<B> From<&PromiseHandle<B>> for PromiseId {
    fn from(handle: &PromiseHandle<B>) -> Self {
        handle.id
    }
}

/// Read-only erased view of any promise in a [`PromiseGraph`], passed to
/// observation filters (`observes`), subjective assessments (`resolve`), and
/// [`Observed::promise`].
pub struct PromiseRef<'a, A> {
    id: PromiseId,
    promiser: &'a A,
    polarity: Polarity,
    target: &'a BTreeSet<A>,
    scope: &'a BTreeSet<A>,
    body_type_id: TypeId,
}

impl<A> Clone for PromiseRef<'_, A> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<A> Copy for PromiseRef<'_, A> {}

impl<A: fmt::Debug> fmt::Debug for PromiseRef<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PromiseRef")
            .field("id", &self.id)
            .field("promiser", self.promiser)
            .field("polarity", &self.polarity)
            .field("target", self.target)
            .field("scope", self.scope)
            .finish_non_exhaustive()
    }
}

impl<'a, A> PromiseRef<'a, A> {
    /// Returns this promise's unique [`PromiseId`].
    #[must_use]
    pub const fn id(&self) -> PromiseId {
        self.id
    }

    /// Returns `true` if this reference points to the exact promise identified by `handle`.
    #[must_use]
    pub const fn is<B>(&self, handle: PromiseHandle<B>) -> bool {
        self.id.0 == handle.id.0
    }

    /// Returns the autonomous agent making this promise.
    #[must_use]
    pub const fn promiser(&self) -> &'a A {
        self.promiser
    }

    /// Returns the algebraic polarity (`+` offer or `-` acceptance).
    #[must_use]
    pub const fn polarity(&self) -> Polarity {
        self.polarity
    }

    /// Returns the intended recipients addressed by this promise (who can act on it).
    #[must_use]
    pub const fn target(&self) -> &'a BTreeSet<A> {
        self.target
    }

    /// Returns the visibility scope `σ` (who can observe this promise; `promiser` always observes its own).
    #[must_use]
    pub const fn scope(&self) -> &'a BTreeSet<A> {
        self.scope
    }

    /// Returns the [`TypeId`] of this promise's resolved payload type `B`.
    #[must_use]
    pub const fn body_type_id(&self) -> TypeId {
        self.body_type_id
    }

    /// Returns `true` if this promise produces payload type `B`.
    #[must_use]
    pub fn body_is<B: 'static>(&self) -> bool {
        self.body_type_id == TypeId::of::<B>()
    }
}

/// Single observed dependency passed into a [`Promise`]'s evaluation function.
pub struct Observed<'a, A, V> {
    /// Read-only view of the observed promise.
    pub promise: PromiseRef<'a, A>,
    body: Option<&'a (dyn Any + Send + Sync)>,
    /// Subjective assessment `α(observer, observed_promise)` returned by the observer.
    pub assessment: V,
}

impl<A: fmt::Debug, V: fmt::Debug> fmt::Debug for Observed<'_, A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Observed")
            .field("promise", &self.promise)
            .field("active", &self.body.is_some())
            .field("assessment", &self.assessment)
            .finish()
    }
}

impl<'a, A, V> Observed<'a, A, V> {
    /// Returns the observed promise's resolved body if active and of type `B`.
    #[must_use]
    pub fn body<B: 'static>(&self) -> Option<&'a B> {
        self.body.and_then(|b| b.downcast_ref::<B>())
    }

    /// Returns `true` if the observed promise resolved to an active body (`Some(_)`).
    #[must_use]
    pub const fn is_active(&self) -> bool {
        self.body.is_some()
    }
}

type ObservesFn<A> = Arc<dyn Fn(PromiseRef<'_, A>) -> bool + Send + Sync>;
type EvalFn<A, V> =
    Arc<dyn Fn(&[Observed<'_, A, V>]) -> Option<Box<dyn Any + Send + Sync>> + Send + Sync>;

enum Behavior<A, V> {
    Fixed(Arc<dyn Fn() -> Box<dyn Any + Send + Sync> + Send + Sync>),
    Computed {
        observes: ObservesFn<A>,
        eval: EvalFn<A, V>,
    },
}

impl<A, V> Clone for Behavior<A, V> {
    fn clone(&self) -> Self {
        match self {
            Self::Fixed(f) => Self::Fixed(Arc::clone(f)),
            Self::Computed { observes, eval } => Self::Computed {
                observes: Arc::clone(observes),
                eval: Arc::clone(eval),
            },
        }
    }
}

struct ErasedPromise<A, V> {
    id: PromiseId,
    promiser: A,
    polarity: Polarity,
    target: BTreeSet<A>,
    scope: BTreeSet<A>,
    body_type_id: TypeId,
    behavior: Behavior<A, V>,
}

impl<A: Clone, V> Clone for ErasedPromise<A, V> {
    fn clone(&self) -> Self {
        Self {
            id: self.id,
            promiser: self.promiser.clone(),
            polarity: self.polarity,
            target: self.target.clone(),
            scope: self.scope.clone(),
            body_type_id: self.body_type_id,
            behavior: self.behavior.clone(),
        }
    }
}

impl<A: fmt::Debug, V> fmt::Debug for ErasedPromise<A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Promise")
            .field("id", &self.id)
            .field("promiser", &self.promiser)
            .field("polarity", &self.polarity)
            .field("target", &self.target)
            .field("scope", &self.scope)
            .finish_non_exhaustive()
    }
}

impl<A, V> ErasedPromise<A, V> {
    const fn as_ref(&self) -> PromiseRef<'_, A> {
        PromiseRef {
            id: self.id,
            promiser: &self.promiser,
            polarity: self.polarity,
            target: &self.target,
            scope: &self.scope,
            body_type_id: self.body_type_id,
        }
    }

    fn observes(&self, other: PromiseRef<'_, A>) -> bool {
        match &self.behavior {
            Behavior::Fixed(_) => false,
            Behavior::Computed { observes, .. } => observes(other),
        }
    }

    fn eval(&self, observed: &[Observed<'_, A, V>]) -> Option<Box<dyn Any + Send + Sync>> {
        match &self.behavior {
            Behavior::Fixed(make_body) => Some(make_body()),
            Behavior::Computed { eval, .. } => eval(observed),
        }
    }
}

/// Concrete autonomous Promise (`arXiv:0810.3294v5`, `1401.3381v1`, `2606.08552v1`).
///
/// Each promise is self-contained with its own payload type `B`: construct an
/// unconditional promise with [`Promise::fixed`] or a dependent promise with
/// [`Promise::new`], then compose heterogeneous promises directly inside one
/// [`PromiseGraph<A, V>`].
pub struct Promise<A, B, V> {
    inner: ErasedPromise<A, V>,
    _body: PhantomData<fn() -> B>,
}

impl<A: Clone, B, V> Clone for Promise<A, B, V> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
            _body: PhantomData,
        }
    }
}

impl<A: fmt::Debug, B, V> fmt::Debug for Promise<A, B, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.inner.fmt(f)
    }
}

impl<A, B: Send + Sync + 'static, V> Promise<A, B, V> {
    /// Creates an unconditional promise that observes nothing and always resolves to `Some(body)`.
    ///
    /// Initializes visibility `scope = target.clone()` (override with [`Self::with_scope`]
    /// when visibility differs from `target`, e.g. for silent-listener auditors or
    /// Complete Information surface visibility).
    #[must_use]
    pub fn fixed<I>(promiser: A, polarity: Polarity, target: I, body: B) -> Self
    where
        A: Ord + Clone,
        B: Clone,
        I: IntoIterator<Item = A>,
    {
        let target: BTreeSet<A> = target.into_iter().collect();
        let scope = target.clone();
        Self {
            inner: ErasedPromise {
                id: PromiseId::fresh(),
                promiser,
                polarity,
                target,
                scope,
                body_type_id: TypeId::of::<B>(),
                behavior: Behavior::Fixed(Arc::new(move || Box::new(body.clone()))),
            },
            _body: PhantomData,
        }
    }

    /// Creates a promise with a voluntary observation filter `observes` and pure evaluation
    /// function `eval`.
    ///
    /// Initializes visibility `scope = target.clone()` (override with [`Self::with_scope`]).
    /// `observes` is invoked only for promises admissible under the Bilateral Promise Law
    /// ([`PromiseGraph::can_depend`]).
    #[must_use]
    pub fn new<I, O, E>(promiser: A, polarity: Polarity, target: I, observes: O, eval: E) -> Self
    where
        A: Ord + Clone,
        I: IntoIterator<Item = A>,
        O: Fn(PromiseRef<'_, A>) -> bool + Send + Sync + 'static,
        E: Fn(&[Observed<'_, A, V>]) -> Option<B> + Send + Sync + 'static,
    {
        let target: BTreeSet<A> = target.into_iter().collect();
        let scope = target.clone();
        Self {
            inner: ErasedPromise {
                id: PromiseId::fresh(),
                promiser,
                polarity,
                target,
                scope,
                body_type_id: TypeId::of::<B>(),
                behavior: Behavior::Computed {
                    observes: Arc::new(observes),
                    eval: Arc::new(move |obs| {
                        eval(obs).map(|b| -> Box<dyn Any + Send + Sync> { Box::new(b) })
                    }),
                },
            },
            _body: PhantomData,
        }
    }

    /// Overrides the visibility `scope` (`σ`) with an explicit set of observing agents
    /// (`promiser` always observes its own promises automatically).
    #[must_use]
    pub fn with_scope(mut self, scope: impl IntoIterator<Item = A>) -> Self
    where
        A: Ord,
    {
        self.inner.scope = scope.into_iter().collect();
        self
    }

    /// Returns this promise's unique [`PromiseId`].
    #[must_use]
    pub const fn id(&self) -> PromiseId {
        self.inner.id
    }

    /// Returns a compile-time typed [`PromiseHandle<B>`] for this promise (valid before
    /// and after insertion or [`PromiseGraph::merge`]).
    #[must_use]
    pub const fn handle(&self) -> PromiseHandle<B> {
        PromiseHandle {
            id: self.inner.id,
            _body: PhantomData,
        }
    }

    /// Returns the autonomous agent making this promise.
    #[must_use]
    pub const fn promiser(&self) -> &A {
        &self.inner.promiser
    }

    /// Returns the algebraic polarity (`+` offer or `-` acceptance).
    #[must_use]
    pub const fn polarity(&self) -> Polarity {
        self.inner.polarity
    }

    /// Returns the intended recipients addressed by this promise (who can act on it).
    #[must_use]
    pub const fn target(&self) -> &BTreeSet<A> {
        &self.inner.target
    }

    /// Returns the visibility scope `σ` (who can observe this promise).
    #[must_use]
    pub const fn scope(&self) -> &BTreeSet<A> {
        &self.inner.scope
    }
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
pub struct Resolved<A> {
    bodies: BTreeMap<PromiseId, Option<Box<dyn Any + Send + Sync>>>,
    owners: BTreeMap<PromiseId, A>,
    /// Assigned topological stratum rank per promise (`0` for root promises).
    pub strata: BTreeMap<PromiseId, usize>,
}

impl<A: fmt::Debug> fmt::Debug for Resolved<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let active: BTreeMap<PromiseId, bool> = self
            .bodies
            .iter()
            .map(|(id, body)| (*id, body.is_some()))
            .collect();
        f.debug_struct("Resolved")
            .field("active", &active)
            .field("strata", &self.strata)
            .finish_non_exhaustive()
    }
}

impl<A: Eq> Resolved<A> {
    /// Returns the strongly typed resolved body of `handle` if it evaluated to `Some(body)`.
    #[must_use]
    pub fn get<B: 'static>(&self, handle: PromiseHandle<B>) -> Option<&B> {
        self.get_by_id(handle.id)
    }

    /// Returns the resolved body of `id` downcast to `B` if active and of type `B`.
    #[must_use]
    pub fn get_by_id<B: 'static>(&self, id: PromiseId) -> Option<&B> {
        self.bodies
            .get(&id)
            .and_then(Option::as_deref)
            .and_then(|b| b.downcast_ref::<B>())
    }

    /// Returns `true` if `promise` resolved to an active body (`Some(_)`).
    #[must_use]
    pub fn is_active(&self, promise: impl Into<PromiseId>) -> bool {
        let id = promise.into();
        self.bodies.get(&id).is_some_and(Option::is_some)
    }

    /// Iterates over all promise IDs owned by `agent`.
    pub fn by_agent<'a>(&'a self, agent: &'a A) -> impl Iterator<Item = PromiseId> + 'a {
        self.owners
            .iter()
            .filter(move |(_, owner)| *owner == agent)
            .map(|(id, _)| *id)
    }
}

/// Complete Promise Graph (`arXiv:0810.3294v5`): autonomous agents, spatial containment
/// with opaque boundaries, and heterogeneous [`Promise<A, B, V>`] values.
pub struct PromiseGraph<A, V> {
    containment: Containment<A>,
    promises: BTreeMap<PromiseId, ErasedPromise<A, V>>,
}

impl<A: Clone, V> Clone for PromiseGraph<A, V> {
    fn clone(&self) -> Self {
        Self {
            containment: self.containment.clone(),
            promises: self.promises.clone(),
        }
    }
}

impl<A: fmt::Debug, V> fmt::Debug for PromiseGraph<A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PromiseGraph")
            .field("containment", &self.containment)
            .field("promises", &self.promises)
            .finish()
    }
}

impl<A: Ord + Clone, V> Default for PromiseGraph<A, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Ord + Clone, V> PromiseGraph<A, V> {
    /// Creates an empty promise graph.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            containment: Containment::new(),
            promises: BTreeMap::new(),
        }
    }

    /// Registers an autonomous agent.
    pub fn add_agent(&mut self, agent: A) {
        self.containment.add_agent(agent);
    }

    /// Sets whether `agent`'s boundary acts as an opaque event horizon (registering `agent`).
    pub fn set_opaque(&mut self, agent: A, opaque: bool) {
        self.containment.set_opaque(agent, opaque);
    }

    /// Places `child` inside containing superagent `superagent` (`superagent +Contains child`).
    ///
    /// # Errors
    /// Returns [`ContainmentError`] on self-containment, cycles, or conflicting reparenting.
    pub fn contain(&mut self, superagent: A, child: A) -> Result<(), ContainmentError<A>> {
        self.containment.contain(superagent, child)
    }

    /// Inserts a heterogeneous [`Promise<A, B, V>`] into the graph (registering its promiser)
    /// and returns its compile-time typed [`PromiseHandle<B>`].
    pub fn add_promise<B: Send + Sync + 'static>(
        &mut self,
        promise: Promise<A, B, V>,
    ) -> PromiseHandle<B> {
        let handle = promise.handle();
        self.containment.add_agent(promise.inner.promiser.clone());
        self.promises.insert(handle.id, promise.inner);
        handle
    }

    /// Merges another [`PromiseGraph`] into `self`, preserving containment invariants and
    /// all existing [`PromiseHandle`] values.
    ///
    /// # Errors
    /// Returns [`ContainmentError`] if merging containment edges causes a cycle or conflicting parent.
    pub fn merge(&mut self, other: Self) -> Result<(), ContainmentError<A>> {
        for a in other.containment.agents {
            self.containment.add_agent(a);
        }
        for a in other.containment.opaque {
            self.containment.set_opaque(a, true);
        }
        for (child, parent) in other.containment.parent {
            self.containment.contain(parent, child)?;
        }
        for (id, p) in other.promises {
            self.containment.add_agent(p.promiser.clone());
            self.promises.insert(id, p);
        }
        Ok(())
    }

    /// All registered agents in deterministic sorted order.
    #[must_use]
    pub const fn agents(&self) -> &BTreeSet<A> {
        &self.containment.agents
    }

    /// Returns the immediate containing superagent of `agent`, if any.
    #[must_use]
    pub fn parent_of<Q>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.parent_of(agent)
    }

    /// Returns `true` if `agent` is marked opaque.
    #[must_use]
    pub fn is_opaque<Q>(&self, agent: &Q) -> bool
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.is_opaque(agent)
    }

    /// Looks up a read-only view of promise `id`.
    #[must_use]
    pub fn promise(&self, id: impl Into<PromiseId>) -> Option<PromiseRef<'_, A>> {
        self.promises.get(&id.into()).map(ErasedPromise::as_ref)
    }

    /// Iterates over all promises in deterministic order.
    pub fn promises(&self) -> impl Iterator<Item = PromiseRef<'_, A>> {
        self.promises.values().map(ErasedPromise::as_ref)
    }

    /// Iterates over all promises owned by `agent`.
    pub fn promises_by<'a>(&'a self, agent: &'a A) -> impl Iterator<Item = PromiseRef<'a, A>> {
        self.promises
            .values()
            .filter(move |p| &p.promiser == agent)
            .map(ErasedPromise::as_ref)
    }

    /// Checks whether `a` and `b` respect every opaque superagent boundary (`noOpaqueWall`).
    #[must_use]
    pub fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
        self.containment.no_opaque_wall(a, b)
    }

    /// Returns the nearest strict opaque ancestor ("chamber") of `agent`, if any.
    #[must_use]
    pub fn chamber_of<Q>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.chamber_of(agent)
    }

    /// Computes the $O(1)$ nearest-opaque-ancestor chamber map (`noOpaqueWall_iff_sameChamberOrBorder`).
    #[must_use]
    pub fn chamber_map(&self) -> BTreeMap<A, Option<A>> {
        self.containment.chamber_map()
    }

    /// Immediate `child -> parent` containment map.
    #[must_use]
    pub const fn parents(&self) -> &BTreeMap<A, A> {
        &self.containment.parent
    }

    /// All agents marked opaque.
    #[must_use]
    pub const fn opaque_agents(&self) -> &BTreeSet<A> {
        &self.containment.opaque
    }

    /// Returns `true` if `ancestor` strictly contains `descendant` (`ancestor ≺⁺ descendant`).
    #[must_use]
    pub fn is_strict_ancestor<Q>(&self, ancestor: &Q, descendant: &Q) -> bool
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.containment.is_strict_ancestor(ancestor, descendant)
    }

    /// Returns `true` if `observer` is in `promise`'s effective visibility scope (`inScope`).
    #[must_use]
    pub fn in_scope(&self, observer: &A, promise: impl Into<PromiseId>) -> bool {
        self.promises
            .get(&promise.into())
            .is_some_and(|p| &p.promiser == observer || p.scope.contains(observer))
    }

    /// Uniform epistemic visibility rule (`canObserve`): `observer` can observe and assess
    /// `promise` iff `observer` is in `promise`'s `scope` and no opaque boundary separates
    /// `observer` from `promise`'s promiser.
    #[must_use]
    pub fn can_observe(&self, observer: &A, promise: impl Into<PromiseId>) -> bool {
        self.promises.get(&promise.into()).is_some_and(|p| {
            (&p.promiser == observer || p.scope.contains(observer))
                && self.containment.no_opaque_wall(observer, &p.promiser)
        })
    }

    /// Exact Promise Theory causal dependency admissibility (`canDepend`):
    /// `promise` may causally depend on `dep` iff `dep != promise`, `dep` is visible to
    /// `promise.promiser()` under `scope` and opaque walls (`can_observe`), AND either:
    /// - `dep.promiser()` lies inside `promise.promiser()`'s containment boundary (`a == b` or
    ///   `a ≺⁺ b`, covering self-reliance, assisted reliance via own `-` promises, and
    ///   superagent emergence per Burgess Lemma L1975), OR
    /// - `(promise, dep)` form a bilateral opposite-polarity binding
    ///   (`polarity != dep.polarity && promiser ∈ dep.target && dep.promiser ∈ promise.target`).
    #[must_use]
    pub fn can_depend(&self, promise: impl Into<PromiseId>, dep: impl Into<PromiseId>) -> bool {
        let Some(p) = self.promises.get(&promise.into()) else {
            return false;
        };
        let Some(d) = self.promises.get(&dep.into()) else {
            return false;
        };
        let chambers = self.containment.chamber_map();
        self.can_depend_with_chambers(p, d, &chambers)
    }

    fn can_depend_with_chambers(
        &self,
        p: &ErasedPromise<A, V>,
        d: &ErasedPromise<A, V>,
        chambers: &BTreeMap<A, Option<A>>,
    ) -> bool {
        if d.id == p.id {
            return false;
        }
        let a = &p.promiser;
        let b = &d.promiser;
        let in_scope = b == a || d.scope.contains(a);
        if !in_scope || !Containment::no_opaque_wall_with_chambers(chambers, a, b) {
            return false;
        }
        let in_boundary = a == b || self.containment.is_strict_ancestor(a, b);
        let bilateral = p.polarity != d.polarity && d.target.contains(a) && p.target.contains(b);
        in_boundary || bilateral
    }

    /// Exact autonomy-, polarity-, target-, and boundary-guarded static dependencies of `promise`.
    #[must_use]
    pub fn dependencies_of(&self, promise: impl Into<PromiseId>) -> Vec<PromiseId> {
        let id = promise.into();
        let Some(p) = self.promises.get(&id) else {
            return Vec::new();
        };
        let chambers = self.containment.chamber_map();
        self.deps_with_chambers(p, &chambers)
    }

    fn deps_with_chambers(
        &self,
        p: &ErasedPromise<A, V>,
        chambers: &BTreeMap<A, Option<A>>,
    ) -> Vec<PromiseId> {
        self.promises
            .values()
            .filter_map(|d| {
                (self.can_depend_with_chambers(p, d, chambers) && p.observes(d.as_ref()))
                    .then_some(d.id)
            })
            .collect()
    }

    /// Runs static structural diagnostics across targets, scopes, opaque walls, and
    /// Burgess Complete Information (`arXiv:1505.01716v1` Def. L475).
    #[must_use]
    pub fn lint(&self) -> Vec<Diagnostic<A, PromiseId>> {
        let chambers = self.containment.chamber_map();
        let mut out = Vec::new();

        for p in self.promises.values() {
            let promiser = &p.promiser;
            for t in &p.target {
                if !self.containment.agents.contains(t) {
                    out.push(Diagnostic::UnknownAgent {
                        promise: p.id,
                        agent: t.clone(),
                    });
                }
                if t != promiser && !p.scope.contains(t) {
                    out.push(Diagnostic::TargetOutsideScope {
                        promise: p.id,
                        target: t.clone(),
                    });
                }
                if !Containment::no_opaque_wall_with_chambers(&chambers, promiser, t) {
                    out.push(Diagnostic::TargetBehindOpaqueWall {
                        promise: p.id,
                        target: t.clone(),
                    });
                }
            }
            for s in &p.scope {
                if !p.target.contains(s) && !self.containment.agents.contains(s) {
                    out.push(Diagnostic::UnknownAgent {
                        promise: p.id,
                        agent: s.clone(),
                    });
                }
            }

            // Complete Information: if `p` depends on another promise `d` by the SAME promiser,
            // every reachable target of `p` should be able to observe `d`.
            for dep_id in self.deps_with_chambers(p, &chambers) {
                let Some(dep) = self.promises.get(&dep_id) else {
                    continue;
                };
                if &dep.promiser != promiser {
                    continue;
                }
                for t in &p.target {
                    if !Containment::no_opaque_wall_with_chambers(&chambers, promiser, t) {
                        continue;
                    }
                    let target_sees_dep = t == &dep.promiser || dep.scope.contains(t);
                    if !target_sees_dep {
                        out.push(Diagnostic::IncompleteInformation {
                            promise: p.id,
                            dependency: dep_id,
                            blind_target: t.clone(),
                        });
                    }
                }
            }
        }

        out
    }

    /// Computes minimal acyclic topological stratum ranks via Kahn's algorithm.
    ///
    /// Every dependency `d ∈ deps(p)` receives `rank(d) < rank(p)`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the observation dependency graph contains any causal cycle.
    pub fn stratify(&self) -> Result<BTreeMap<PromiseId, usize>, CycleError<PromiseId>> {
        let chambers = self.containment.chamber_map();
        let mut in_deg: BTreeMap<PromiseId, usize> =
            self.promises.keys().map(|id| (*id, 0usize)).collect();
        let mut dependents: BTreeMap<PromiseId, Vec<PromiseId>> = BTreeMap::new();

        for p in self.promises.values() {
            let ds = self.deps_with_chambers(p, &chambers);
            if let Some(slot) = in_deg.get_mut(&p.id) {
                *slot = ds.len();
            }
            for d in ds {
                dependents.entry(d).or_default().push(p.id);
            }
        }

        let mut queue: VecDeque<PromiseId> = in_deg
            .iter()
            .filter_map(|(id, deg)| (*deg == 0).then_some(*id))
            .collect();
        let mut strata: BTreeMap<PromiseId, usize> = queue.iter().map(|id| (*id, 0usize)).collect();
        let mut processed = 0usize;

        while let Some(u) = queue.pop_front() {
            processed = processed.saturating_add(1);
            let u_rank = strata.get(&u).copied().unwrap_or(0);
            if let Some(nexts) = dependents.get(&u) {
                for &v in nexts {
                    let candidate = u_rank.saturating_add(1);
                    let entry = strata.entry(v).or_insert(0);
                    if candidate > *entry {
                        *entry = candidate;
                    }
                    if let Some(deg) = in_deg.get_mut(&v) {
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
                .filter_map(|(id, deg)| (deg > 0).then_some(id))
                .collect();
            return Err(CycleError { cycle });
        }

        Ok(strata)
    }

    /// Evaluates the entire promise graph in a single topological pass under the
    /// subjective observer-local assessment `assess(observer, promise) -> V`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the graph contains a causal dependency cycle.
    pub fn resolve<F>(&self, mut assess: F) -> Result<Resolved<A>, CycleError<PromiseId>>
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        let strata = self.stratify()?;
        let chambers = self.containment.chamber_map();

        let mut by_stratum: BTreeMap<usize, Vec<PromiseId>> = BTreeMap::new();
        for (&id, &rank) in &strata {
            by_stratum.entry(rank).or_default().push(id);
        }

        let mut bodies: BTreeMap<PromiseId, Option<Box<dyn Any + Send + Sync>>> = BTreeMap::new();
        let mut owners: BTreeMap<PromiseId, A> = BTreeMap::new();

        for ids in by_stratum.values() {
            for &id in ids {
                let Some(p) = self.promises.get(&id) else {
                    continue;
                };
                let dep_ids = self.deps_with_chambers(p, &chambers);
                let mut obs_slice: Vec<Observed<'_, A, V>> = Vec::with_capacity(dep_ids.len());
                for dep_id in dep_ids {
                    let Some(dep) = self.promises.get(&dep_id) else {
                        continue;
                    };
                    let body = bodies.get(&dep_id).and_then(Option::as_deref);
                    let val = assess(&p.promiser, dep.as_ref());
                    obs_slice.push(Observed {
                        promise: dep.as_ref(),
                        body,
                        assessment: val,
                    });
                }
                let result = p.eval(&obs_slice);
                bodies.insert(id, result);
                owners.insert(id, p.promiser.clone());
            }
        }

        Ok(Resolved {
            bodies,
            owners,
            strata,
        })
    }
}

impl<A: Ord + Clone> PromiseGraph<A, bool> {
    /// Resolves the graph under the optimistic boolean assessment `α(_, _) = true`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the graph contains a causal dependency cycle.
    pub fn resolve_optimistic(&self) -> Result<Resolved<A>, CycleError<PromiseId>> {
        self.resolve(|_, _| true)
    }
}
