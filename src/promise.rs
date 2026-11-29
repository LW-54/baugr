//! Pure Minimal Promise Theory Core (`baugr` v0.8, F1 Acyclic Stratified) — Public Interface.
//!
//! This module defines the pure public Promise Theory vocabulary and thin opaque
//! facades (`#[repr(transparent)]`) backed by the private fractal implementation
//! tree in `crate::backend::promise`.
//!
//! Derived from Bergstra & Burgess (`arXiv:0810.3294v5`, `1401.3381v1`, `1411.5563`,
//! `1505.01716v1`, `2606.08552v1`) and mirrored 1:1 by `lean/Baugr/Promise.lean`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::any::{Any, TypeId};
use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::ops::Deref;
use core::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

use crate::backend::promise::{PromiseCore, PromiseGraphCore, ResolvedCore};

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
    pub(crate) fn fresh() -> Self {
        Self(NEXT_PROMISE_ID.fetch_add(1, AtomicOrdering::Relaxed))
    }
}

/// Compile-time typed handle to a [`Promise<A, B, V>`] with payload type `B`.
///
/// Retrieving a resolved body via [`Resolved::get`] or [`Observations::get`] returns
/// `Option<&B>` directly without manual downcasting.
pub struct PromiseHandle<B> {
    id: PromiseId,
    _body: PhantomData<fn() -> B>,
}

impl<B> PromiseHandle<B> {
    #[inline]
    pub(crate) const fn from_id(id: PromiseId) -> Self {
        Self {
            id,
            _body: PhantomData,
        }
    }

    /// Returns the underlying untyped [`PromiseId`].
    #[inline]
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
    #[inline]
    fn from(handle: PromiseHandle<B>) -> Self {
        handle.id
    }
}

impl<B> From<&PromiseHandle<B>> for PromiseId {
    #[inline]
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
    #[inline]
    pub(crate) const fn from_parts(
        id: PromiseId,
        promiser: &'a A,
        polarity: Polarity,
        target: &'a BTreeSet<A>,
        scope: &'a BTreeSet<A>,
        body_type_id: TypeId,
    ) -> Self {
        Self {
            id,
            promiser,
            polarity,
            target,
            scope,
            body_type_id,
        }
    }

    /// Returns this promise's unique [`PromiseId`].
    #[inline]
    #[must_use]
    pub const fn id(&self) -> PromiseId {
        self.id
    }

    /// Returns `true` if this reference points to the exact promise identified by `handle`.
    #[inline]
    #[must_use]
    pub const fn is<B>(&self, handle: PromiseHandle<B>) -> bool {
        self.id.0 == handle.id.0
    }

    /// Returns the autonomous agent making this promise.
    #[inline]
    #[must_use]
    pub const fn promiser(&self) -> &'a A {
        self.promiser
    }

    /// Returns the algebraic polarity (`+` offer or `-` acceptance).
    #[inline]
    #[must_use]
    pub const fn polarity(&self) -> Polarity {
        self.polarity
    }

    /// Returns the intended recipients addressed by this promise (who can act on it).
    #[inline]
    #[must_use]
    pub const fn target(&self) -> &'a BTreeSet<A> {
        self.target
    }

    /// Returns the visibility scope `σ` (who can observe this promise; `promiser` always observes its own).
    #[inline]
    #[must_use]
    pub const fn scope(&self) -> &'a BTreeSet<A> {
        self.scope
    }

    /// Returns the [`TypeId`] of this promise's resolved payload type `B`.
    #[inline]
    #[must_use]
    pub const fn body_type_id(&self) -> TypeId {
        self.body_type_id
    }

    /// Returns `true` if this promise produces payload type `B`.
    #[inline]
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
    #[inline]
    pub(crate) const fn from_parts(
        promise: PromiseRef<'a, A>,
        body: Option<&'a (dyn Any + Send + Sync)>,
        assessment: V,
    ) -> Self {
        Self {
            promise,
            body,
            assessment,
        }
    }

    /// Returns the observed promise's unique [`PromiseId`].
    #[inline]
    #[must_use]
    pub const fn id(&self) -> PromiseId {
        self.promise.id
    }

    /// Returns `true` if this entry observes the exact promise identified by `handle`.
    #[inline]
    #[must_use]
    pub const fn is<B>(&self, handle: PromiseHandle<B>) -> bool {
        self.promise.is(handle)
    }

    /// Returns the autonomous agent making the observed promise.
    #[inline]
    #[must_use]
    pub const fn promiser(&self) -> &'a A {
        self.promise.promiser
    }

    /// Returns the observed promise's resolved body if active and of type `B`.
    #[inline]
    #[must_use]
    pub fn body<B: 'static>(&self) -> Option<&'a B> {
        if self.promise.body_type_id != TypeId::of::<B>() {
            return None;
        }
        self.body.and_then(|b| b.downcast_ref::<B>())
    }

    /// Returns the strongly typed resolved body if this entry matches `handle` and is active.
    #[inline]
    #[must_use]
    pub fn body_of<B: 'static>(&self, handle: PromiseHandle<B>) -> Option<&'a B> {
        self.is(handle).then(|| self.body::<B>()).flatten()
    }

    /// Returns `true` if the observed promise resolved to an active body (`Some(_)`).
    #[inline]
    #[must_use]
    pub const fn is_active(&self) -> bool {
        self.body.is_some()
    }
}

/// Read-only typed view of the resolved dependencies observed by a [`Promise`]'s
/// evaluation function.
///
/// Wraps `&[Observed<A, V>]` at zero cost (implementing [`Deref`] to `[Observed<A, V>]`
/// and [`IntoIterator`]), while preserving the compile-time payload type `B` of
/// [`PromiseHandle<B>`] via [`Self::get`] and filtering active payloads by type via
/// [`Self::of`].
pub struct Observations<'a, A, V> {
    slice: &'a [Observed<'a, A, V>],
}

impl<A, V> Clone for Observations<'_, A, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<A, V> Copy for Observations<'_, A, V> {}

impl<A: fmt::Debug, V: fmt::Debug> fmt::Debug for Observations<'_, A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.slice).finish()
    }
}

impl<'a, A, V> Observations<'a, A, V> {
    #[inline]
    pub(crate) const fn from_slice(slice: &'a [Observed<'a, A, V>]) -> Self {
        Self { slice }
    }

    /// Returns the underlying slice of [`Observed`] entries.
    #[inline]
    #[must_use]
    pub const fn as_slice(&self) -> &'a [Observed<'a, A, V>] {
        self.slice
    }

    /// Looks up the raw [`Observed`] entry for `promise` (even if it resolved inactive).
    #[inline]
    #[must_use]
    pub fn find(&self, promise: impl Into<PromiseId>) -> Option<&'a Observed<'a, A, V>> {
        let id = promise.into();
        self.slice.iter().find(|o| o.promise.id == id)
    }

    /// Looks up `handle` and returns its strongly typed active body paired with its
    /// [`Observed`] metadata and subjective `assessment` (`None` if unobserved or inactive).
    #[inline]
    #[must_use]
    pub fn get<B: 'static>(
        &self,
        handle: PromiseHandle<B>,
    ) -> Option<(&'a B, &'a Observed<'a, A, V>)> {
        let entry = self.find(handle)?;
        Some((entry.body::<B>()?, entry))
    }

    /// Iterates over all observed promises that resolved active with payload type `B`,
    /// yielding `(body, observed)` so subjective `observed.assessment` remains explicit.
    #[inline]
    pub fn of<B: 'static>(&self) -> impl Iterator<Item = (&'a B, &'a Observed<'a, A, V>)> + 'a {
        self.slice
            .iter()
            .filter_map(|o| o.body::<B>().map(|b| (b, o)))
    }
}

impl<'a, A, V> Deref for Observations<'a, A, V> {
    type Target = [Observed<'a, A, V>];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.slice
    }
}

impl<'a, A, V> IntoIterator for Observations<'a, A, V> {
    type Item = &'a Observed<'a, A, V>;
    type IntoIter = core::slice::Iter<'a, Observed<'a, A, V>>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.slice.iter()
    }
}

impl<'a, A, V> IntoIterator for &Observations<'a, A, V> {
    type Item = &'a Observed<'a, A, V>;
    type IntoIter = core::slice::Iter<'a, Observed<'a, A, V>>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.slice.iter()
    }
}

/// Error returned when a containment edge violates the acyclic forest invariant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContainmentError<A> {
    /// An agent cannot contain itself.
    SelfContainment(A),
    /// Placing `child` inside `superagent` would create a containment cycle because
    /// `child` already contains `superagent`.
    Cycle {
        /// Intended containing superagent.
        superagent: A,
        /// Intended child that already contains `superagent`.
        child: A,
    },
    /// `child` is already contained inside a different superagent (preventing silent reparenting).
    AlreadyContained {
        /// Agent already belonging to another superagent.
        child: A,
        /// Currently registered containing superagent.
        existing_parent: A,
        /// Attempted conflicting superagent.
        attempted_parent: A,
    },
}

impl<A: fmt::Debug> fmt::Display for ContainmentError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SelfContainment(a) => write!(f, "agent {a:?} cannot contain itself"),
            Self::Cycle { superagent, child } => write!(
                f,
                "containment cycle: placing {child:?} inside {superagent:?} closes a cycle"
            ),
            Self::AlreadyContained {
                child,
                existing_parent,
                attempted_parent,
            } => write!(
                f,
                "agent {child:?} is already contained in {existing_parent:?}, cannot reparent into {attempted_parent:?}"
            ),
        }
    }
}

impl<A: fmt::Debug> core::error::Error for ContainmentError<A> {}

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

/// Concrete autonomous Promise (`arXiv:0810.3294v5`, `1401.3381v1`, `2606.08552v1`).
///
/// Each promise is self-contained with its own payload type `B`: construct an
/// unconditional promise with [`Promise::fixed`] or a dependent promise with
/// [`Promise::new`], then compose heterogeneous promises directly inside one
/// [`PromiseGraph<A, V>`].
#[repr(transparent)]
pub struct Promise<A, B, V>(pub(crate) PromiseCore<A, B, V>);

impl<A: Clone, B, V> Clone for Promise<A, B, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: fmt::Debug, B, V> fmt::Debug for Promise<A, B, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<A, B: Send + Sync + 'static, V> Promise<A, B, V> {
    /// Creates an unconditional promise that observes nothing and always resolves to `Some(body)`.
    ///
    /// Initializes visibility `scope = target.clone()` (extend via [`Self::also_visible_to`]
    /// or replace via [`Self::with_scope`]).
    #[inline]
    #[must_use]
    pub fn fixed<I>(promiser: A, polarity: Polarity, target: I, body: B) -> Self
    where
        A: Ord + Clone,
        B: Clone,
        I: IntoIterator<Item = A>,
    {
        Self(PromiseCore::fixed(promiser, polarity, target, body))
    }

    /// Creates a promise with a voluntary observation filter `observes` and pure evaluation
    /// function `eval`.
    ///
    /// Initializes visibility `scope = target.clone()` (extend via [`Self::also_visible_to`]
    /// or replace via [`Self::with_scope`]). `observes` is invoked only for promises admissible
    /// under the Bilateral Promise Law ([`PromiseGraph::can_depend`]).
    #[inline]
    #[must_use]
    pub fn new<I, O, E>(promiser: A, polarity: Polarity, target: I, observes: O, eval: E) -> Self
    where
        A: Ord + Clone,
        I: IntoIterator<Item = A>,
        O: Fn(PromiseRef<'_, A>) -> bool + Send + Sync + 'static,
        E: Fn(Observations<'_, A, V>) -> Option<B> + Send + Sync + 'static,
    {
        Self(PromiseCore::new(promiser, polarity, target, observes, eval))
    }

    /// Overrides the visibility `scope` (`σ`) with an explicit set of observing agents
    /// (`promiser` always observes its own promises automatically).
    #[inline]
    #[must_use]
    pub fn with_scope(self, scope: impl IntoIterator<Item = A>) -> Self
    where
        A: Ord,
    {
        Self(self.0.with_scope(scope))
    }

    /// Extends the visibility `scope` (`σ`) with additional observing agents while keeping
    /// all currently visible agents (preserving `target` by default).
    #[inline]
    #[must_use]
    pub fn also_visible_to(self, observers: impl IntoIterator<Item = A>) -> Self
    where
        A: Ord + Clone,
    {
        Self(self.0.also_visible_to(observers))
    }

    /// Returns this promise's unique [`PromiseId`].
    #[inline]
    #[must_use]
    pub const fn id(&self) -> PromiseId {
        self.0.id()
    }

    /// Returns a compile-time typed [`PromiseHandle<B>`] for this promise (valid before
    /// and after insertion or [`PromiseGraph::merge`]).
    #[inline]
    #[must_use]
    pub const fn handle(&self) -> PromiseHandle<B> {
        self.0.handle()
    }

    /// Returns the autonomous agent making this promise.
    #[inline]
    #[must_use]
    pub const fn promiser(&self) -> &A {
        self.0.promiser()
    }

    /// Returns the algebraic polarity (`+` offer or `-` acceptance).
    #[inline]
    #[must_use]
    pub const fn polarity(&self) -> Polarity {
        self.0.polarity()
    }

    /// Returns the intended recipients addressed by this promise (who can act on it).
    #[inline]
    #[must_use]
    pub const fn target(&self) -> &BTreeSet<A> {
        self.0.target()
    }

    /// Returns the visibility scope `σ` (who can observe this promise).
    #[inline]
    #[must_use]
    pub const fn scope(&self) -> &BTreeSet<A> {
        self.0.scope()
    }
}

/// Resolved state of a [`PromiseGraph`] under a subjective observer-local assessment `α`.
#[repr(transparent)]
pub struct Resolved<A>(pub(crate) ResolvedCore<A>);

impl<A: fmt::Debug> fmt::Debug for Resolved<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<A> Resolved<A> {
    /// Returns the total number of promises in the resolved graph.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` if the resolved graph contains no promises.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Returns the strongly typed resolved body of `handle` if it evaluated to `Some(body)`.
    #[inline]
    #[must_use]
    pub fn get<B: 'static>(&self, handle: PromiseHandle<B>) -> Option<&B> {
        self.0.get(handle)
    }

    /// Returns the resolved body of `id` downcast to `B` if active and of type `B`.
    #[inline]
    #[must_use]
    pub fn get_by_id<B: 'static>(&self, id: PromiseId) -> Option<&B> {
        self.0.get_by_id(id)
    }

    /// Returns `true` if `promise` resolved to an active body (`Some(_)`).
    #[inline]
    #[must_use]
    pub fn is_active(&self, promise: impl Into<PromiseId>) -> bool {
        self.0.is_active(promise.into())
    }

    /// Returns the assigned topological stratum rank of `promise` (`0` for root promises).
    #[inline]
    #[must_use]
    pub fn stratum(&self, promise: impl Into<PromiseId>) -> Option<usize> {
        self.0.stratum(promise.into())
    }

    /// Iterates over all `(PromiseId, stratum_rank)` pairs in deterministic ascending `PromiseId` order.
    #[inline]
    pub fn strata(&self) -> impl ExactSizeIterator<Item = (PromiseId, usize)> + '_ {
        self.0.strata()
    }
}

impl<A: Eq> Resolved<A> {
    /// Iterates over all [`PromiseId`]s owned by `agent` in deterministic order.
    #[inline]
    pub fn by_agent<'a>(&'a self, agent: &'a A) -> impl Iterator<Item = PromiseId> + 'a {
        self.0.by_agent(agent)
    }
}

/// Composable Promise Graph over autonomous agents `A` and subjective assessment type `V`.
///
/// Hosts heterogeneous [`Promise<A, B, V>`] values with distinct concrete payload types `B`
/// side-by-side while enforcing containment invariants, opaque boundaries, uniform epistemic
/// visibility (`can_observe`), the Bilateral Promise Law (`can_depend`), and pure acyclic
/// causal stratification (`stratify`, `resolve`).
#[repr(transparent)]
pub struct PromiseGraph<A, V>(pub(crate) PromiseGraphCore<A, V>);

impl<A: Clone, V> Clone for PromiseGraph<A, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: fmt::Debug, V> fmt::Debug for PromiseGraph<A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<A: Ord + Clone, V> Default for PromiseGraph<A, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Ord + Clone, V> PromiseGraph<A, V> {
    /// Creates an empty [`PromiseGraph`].
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self(PromiseGraphCore::new())
    }

    /// Registers an autonomous agent.
    #[inline]
    pub fn add_agent(&mut self, agent: A) {
        self.0.add_agent(agent);
    }

    /// Sets whether `agent`'s boundary acts as an opaque event horizon (registering `agent`).
    #[inline]
    pub fn set_opaque(&mut self, agent: A, opaque: bool) {
        self.0.set_opaque(agent, opaque);
    }

    /// Places `child` inside containing superagent `superagent` (`superagent +Contains child`).
    ///
    /// # Errors
    /// Returns [`ContainmentError`] on self-containment, cycles, or conflicting reparenting.
    #[inline]
    pub fn contain(&mut self, superagent: A, child: A) -> Result<(), ContainmentError<A>> {
        self.0.contain(superagent, child)
    }

    /// Inserts a heterogeneous [`Promise<A, B, V>`] into the graph (registering its promiser)
    /// and returns its compile-time typed [`PromiseHandle<B>`].
    #[inline]
    pub fn add_promise<B: Send + Sync + 'static>(
        &mut self,
        promise: Promise<A, B, V>,
    ) -> PromiseHandle<B> {
        self.0.add_promise(promise.0)
    }

    /// Merges another [`PromiseGraph`] into `self`, preserving containment invariants and
    /// all existing [`PromiseHandle`] values.
    ///
    /// # Errors
    /// Returns [`ContainmentError`] if merging containment edges causes a cycle or conflicting parent.
    #[inline]
    pub fn merge(&mut self, other: Self) -> Result<(), ContainmentError<A>> {
        self.0.merge(other.0)
    }

    /// All registered agents in deterministic sorted order.
    #[inline]
    #[must_use]
    pub const fn agents(&self) -> &BTreeSet<A> {
        self.0.agents()
    }

    /// Returns the immediate containing superagent of `agent`, if any.
    #[inline]
    #[must_use]
    pub fn parent_of<Q>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.parent_of(agent)
    }

    /// Returns `true` if `agent` is marked opaque.
    #[inline]
    #[must_use]
    pub fn is_opaque<Q>(&self, agent: &Q) -> bool
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.is_opaque(agent)
    }

    /// Looks up a read-only view of promise `id`.
    #[inline]
    #[must_use]
    pub fn promise(&self, id: impl Into<PromiseId>) -> Option<PromiseRef<'_, A>> {
        self.0.promise(id.into())
    }

    /// Iterates over all promises in deterministic order.
    #[inline]
    pub fn promises(&self) -> impl Iterator<Item = PromiseRef<'_, A>> {
        self.0.promises()
    }

    /// Iterates over all promises owned by `agent`.
    #[inline]
    pub fn promises_by<'a>(&'a self, agent: &'a A) -> impl Iterator<Item = PromiseRef<'a, A>> {
        self.0.promises_by(agent)
    }

    /// Checks whether `a` and `b` respect every opaque superagent boundary (`noOpaqueWall`).
    #[inline]
    #[must_use]
    pub fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
        self.0.no_opaque_wall(a, b)
    }

    /// Returns the nearest strict opaque ancestor ("chamber") of `agent`, if any.
    #[inline]
    #[must_use]
    pub fn chamber_of<Q>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.chamber_of(agent)
    }

    /// Computes the $O(1)$ nearest-opaque-ancestor chamber map (`noOpaqueWall_iff_sameChamberOrBorder`).
    #[inline]
    #[must_use]
    pub fn chamber_map(&self) -> BTreeMap<A, Option<A>> {
        self.0.chamber_map()
    }

    /// Immediate `child -> parent` containment map.
    #[inline]
    #[must_use]
    pub const fn parents(&self) -> &BTreeMap<A, A> {
        self.0.parents()
    }

    /// All agents marked opaque.
    #[inline]
    #[must_use]
    pub const fn opaque_agents(&self) -> &BTreeSet<A> {
        self.0.opaque_agents()
    }

    /// Returns `true` if `ancestor` strictly contains `descendant` (`ancestor ≺⁺ descendant`).
    #[inline]
    #[must_use]
    pub fn is_strict_ancestor<Q>(&self, ancestor: &Q, descendant: &Q) -> bool
    where
        A: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.is_strict_ancestor(ancestor, descendant)
    }

    /// Returns `true` if `observer` is in `promise`'s effective visibility scope (`inScope`).
    #[inline]
    #[must_use]
    pub fn in_scope(&self, observer: &A, promise: impl Into<PromiseId>) -> bool {
        self.0.in_scope(observer, promise.into())
    }

    /// Uniform epistemic visibility rule (`canObserve`): `observer` can observe and assess
    /// `promise` iff `observer` is in `promise`'s `scope` and no opaque boundary separates
    /// `observer` from `promise`'s promiser.
    #[inline]
    #[must_use]
    pub fn can_observe(&self, observer: &A, promise: impl Into<PromiseId>) -> bool {
        self.0.can_observe(observer, promise.into())
    }

    /// Exact Promise Theory causal dependency admissibility (`canDepend`).
    #[inline]
    #[must_use]
    pub fn can_depend(&self, promise: impl Into<PromiseId>, dep: impl Into<PromiseId>) -> bool {
        self.0.can_depend(promise.into(), dep.into())
    }

    /// Exact autonomy-, polarity-, target-, and boundary-guarded static dependencies of `promise`.
    #[inline]
    #[must_use]
    pub fn dependencies_of(&self, promise: impl Into<PromiseId>) -> Vec<PromiseId> {
        self.0.dependencies_of(promise.into())
    }

    /// Runs static structural diagnostics across targets, scopes, opaque walls, and
    /// Burgess Complete Information (`arXiv:1505.01716v1` Def. L475).
    #[inline]
    #[must_use]
    pub fn lint(&self) -> Vec<Diagnostic<A, PromiseId>> {
        self.0.lint()
    }

    /// Computes minimal acyclic topological stratum ranks via Kahn's algorithm.
    ///
    /// Every dependency `d ∈ deps(p)` receives `rank(d) < rank(p)`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the observation dependency graph contains any causal cycle.
    #[inline]
    pub fn stratify(&self) -> Result<BTreeMap<PromiseId, usize>, CycleError<PromiseId>> {
        self.0.stratify()
    }

    /// Evaluates the entire promise graph in a single topological pass under the
    /// subjective observer-local assessment `assess(observer, promise) -> V`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the graph contains a causal dependency cycle.
    #[inline]
    pub fn resolve<F>(&self, assess: F) -> Result<Resolved<A>, CycleError<PromiseId>>
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        self.0.resolve(assess).map(Resolved)
    }
}

impl<A: Ord + Clone> PromiseGraph<A, bool> {
    /// Resolves the graph under the optimistic boolean assessment `α(_, _) = true`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the graph contains a causal dependency cycle.
    #[inline]
    pub fn resolve_optimistic(&self) -> Result<Resolved<A>, CycleError<PromiseId>> {
        self.resolve(|_, _| true)
    }
}
