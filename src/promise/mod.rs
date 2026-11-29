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

mod columns;
mod containment;
mod index;

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use core::any::{Any, TypeId};
use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

use columns::{
    BodyColumn, BodyLoc, ColumnPlanner, ColumnSpec, MakeColumnPairFn, is_loc_active, lookup_body,
    make_column_pair_for,
};
use containment::Containment;
pub use containment::ContainmentError;
use index::{Csr, DenseIndex, to_u32, to_usize};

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
    /// Returns the observed promise's resolved body if active and of type `B`.
    #[inline]
    #[must_use]
    pub fn body<B: 'static>(&self) -> Option<&'a B> {
        if self.promise.body_type_id != TypeId::of::<B>() {
            return None;
        }
        self.body.and_then(|b| b.downcast_ref::<B>())
    }

    /// Returns `true` if the observed promise resolved to an active body (`Some(_)`).
    #[inline]
    #[must_use]
    pub const fn is_active(&self) -> bool {
        self.body.is_some()
    }
}

type ObservesFn<A> = Arc<dyn Fn(PromiseRef<'_, A>) -> bool + Send + Sync>;
type EvalIntoFn<A, V> = Arc<dyn Fn(&[Observed<'_, A, V>], &mut dyn Any) -> bool + Send + Sync>;

enum Behavior<A, V> {
    Fixed(Arc<dyn Any + Send + Sync>),
    Computed {
        observes: ObservesFn<A>,
        eval_into: EvalIntoFn<A, V>,
        eval_type_id: TypeId,
        make_pair: MakeColumnPairFn,
    },
}

impl<A, V> Clone for Behavior<A, V> {
    fn clone(&self) -> Self {
        match self {
            Self::Fixed(val) => Self::Fixed(Arc::clone(val)),
            Self::Computed {
                observes,
                eval_into,
                eval_type_id,
                make_pair,
            } => Self::Computed {
                observes: Arc::clone(observes),
                eval_into: Arc::clone(eval_into),
                eval_type_id: *eval_type_id,
                make_pair: *make_pair,
            },
        }
    }
}

struct ErasedPromise<A, V> {
    id: PromiseId,
    promiser: A,
    polarity: Polarity,
    target: BTreeSet<A>,
    /// `None` means visibility `scope` equals `target` (the default); `Some(s)` is an explicit override.
    scope: Option<BTreeSet<A>>,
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
            .field("scope", self.effective_scope())
            .finish_non_exhaustive()
    }
}

impl<A, V> ErasedPromise<A, V> {
    #[inline]
    const fn effective_scope(&self) -> &BTreeSet<A> {
        match &self.scope {
            Some(s) => s,
            None => &self.target,
        }
    }

    #[inline]
    const fn as_ref(&self) -> PromiseRef<'_, A> {
        PromiseRef {
            id: self.id,
            promiser: &self.promiser,
            polarity: self.polarity,
            target: &self.target,
            scope: self.effective_scope(),
            body_type_id: self.body_type_id,
        }
    }
}

/// Borrowed precomputed containment context shared across single-promise queries.
struct DepContext<'a, A> {
    chambers: BTreeMap<&'a A, Option<&'a A>>,
    superagents: BTreeSet<&'a A>,
}

/// Output of a single-pass dense Kahn stratification optionally retaining CSR dependencies.
struct DenseStratification<'a, A, V> {
    index: DenseIndex<'a, A, V>,
    ranks: Vec<usize>,
    deps: Csr,
}

/// Pre-planned typed-column storage and closure-batched execution steps for a graph.
struct ColumnPlan<A, V> {
    locs: Vec<BodyLoc>,
    fixed: Vec<Arc<dyn Any + Send + Sync>>,
    specs: Vec<ColumnSpec>,
    eval_steps: Vec<EvalStep<A, V>>,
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
        Self {
            inner: ErasedPromise {
                id: PromiseId::fresh(),
                promiser,
                polarity,
                target,
                scope: None,
                body_type_id: TypeId::of::<B>(),
                behavior: Behavior::Fixed(Arc::new(body)),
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
        Self {
            inner: ErasedPromise {
                id: PromiseId::fresh(),
                promiser,
                polarity,
                target,
                scope: None,
                body_type_id: TypeId::of::<B>(),
                behavior: Behavior::Computed {
                    observes: Arc::new(observes),
                    eval_into: Arc::new(move |obs, staging| {
                        staging.downcast_mut::<Option<B>>().is_some_and(|slot| {
                            let val = eval(obs);
                            let active = val.is_some();
                            *slot = val;
                            active
                        })
                    }),
                    eval_type_id: TypeId::of::<E>(),
                    make_pair: make_column_pair_for::<B>,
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
        self.inner.scope = Some(scope.into_iter().collect());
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
        self.inner.effective_scope()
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
    ids: Arc<[PromiseId]>,
    locs: Arc<[BodyLoc]>,
    fixed: Arc<[Arc<dyn Any + Send + Sync>]>,
    columns: Vec<Box<dyn BodyColumn>>,
    owners: Arc<[A]>,
    /// Assigned topological stratum rank per promise (`0` for root promises).
    pub strata: BTreeMap<PromiseId, usize>,
}

impl<A: fmt::Debug> fmt::Debug for Resolved<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let active: BTreeMap<PromiseId, bool> = self
            .ids
            .iter()
            .zip(self.locs.iter())
            .map(|(id, &loc)| (*id, is_loc_active(loc, &self.columns)))
            .collect();
        f.debug_struct("Resolved")
            .field("active", &active)
            .field("strata", &self.strata)
            .finish_non_exhaustive()
    }
}

impl<A: Eq> Resolved<A> {
    /// Returns the strongly typed resolved body of `handle` if it evaluated to `Some(body)`.
    #[inline]
    #[must_use]
    pub fn get<B: 'static>(&self, handle: PromiseHandle<B>) -> Option<&B> {
        self.get_by_id(handle.id)
    }

    /// Returns the resolved body of `id` downcast to `B` if active and of type `B`.
    #[inline]
    #[must_use]
    pub fn get_by_id<B: 'static>(&self, id: PromiseId) -> Option<&B> {
        let idx = self.ids.binary_search(&id).ok()?;
        match *self.locs.get(idx)? {
            BodyLoc::Fixed(f_i) => self.fixed.get(to_usize(f_i))?.downcast_ref::<B>(),
            BodyLoc::Column { col, slot } => self
                .columns
                .get(to_usize(col))?
                .as_any()
                .downcast_ref::<Vec<Option<B>>>()?
                .get(to_usize(slot))?
                .as_ref(),
        }
    }

    /// Returns `true` if `promise` resolved to an active body (`Some(_)`).
    #[inline]
    #[must_use]
    pub fn is_active(&self, promise: impl Into<PromiseId>) -> bool {
        let id = promise.into();
        self.ids
            .binary_search(&id)
            .ok()
            .and_then(|idx| self.locs.get(idx).copied())
            .is_some_and(|loc| is_loc_active(loc, &self.columns))
    }

    /// Iterates over all promise IDs owned by `agent`.
    pub fn by_agent<'a>(&'a self, agent: &'a A) -> impl Iterator<Item = PromiseId> + 'a {
        self.ids
            .iter()
            .zip(self.owners.iter())
            .filter(move |(_, owner)| *owner == agent)
            .map(|(id, _)| *id)
    }
}

/// Cold read-only metadata needed only when a promise is observed as a dependency.
struct DepMeta<A> {
    id: PromiseId,
    loc: BodyLoc,
    polarity: Polarity,
    target: BTreeSet<A>,
    scope: Option<BTreeSet<A>>,
    body_type_id: TypeId,
}

impl<A: Clone> Clone for DepMeta<A> {
    fn clone(&self) -> Self {
        Self {
            id: self.id,
            loc: self.loc,
            polarity: self.polarity,
            target: self.target.clone(),
            scope: self.scope.clone(),
            body_type_id: self.body_type_id,
        }
    }
}

impl<A> DepMeta<A> {
    #[inline]
    const fn effective_scope(&self) -> &BTreeSet<A> {
        match &self.scope {
            Some(s) => s,
            None => &self.target,
        }
    }

    #[inline]
    const fn as_ref<'a>(&'a self, promiser: &'a A) -> PromiseRef<'a, A> {
        PromiseRef {
            id: self.id,
            promiser,
            polarity: self.polarity,
            target: &self.target,
            scope: self.effective_scope(),
            body_type_id: self.body_type_id,
        }
    }
}

/// Hot 32-byte execution record stored sequentially in batched topological order
/// `(rank, eval_type_id, promise_idx)` for computed promises only (`Fixed` skipped).
struct EvalStep<A, V> {
    owner_idx: u32,
    col_idx: u32,
    slot_idx: u32,
    eval_into: EvalIntoFn<A, V>,
}

impl<A, V> Clone for EvalStep<A, V> {
    fn clone(&self) -> Self {
        Self {
            owner_idx: self.owner_idx,
            col_idx: self.col_idx,
            slot_idx: self.slot_idx,
            eval_into: Arc::clone(&self.eval_into),
        }
    }
}

/// Pre-compiled, acyclic, immutable execution plan for repeated subjective resolution
/// sweeps over a [`PromiseGraph`].
///
/// Built once via [`PromiseGraph::compile`], which validates acyclicity and freezes
/// dependency discovery, opaque-chamber boundaries, topological strata, and typed
/// column storage so every subsequent [`CompiledGraph::resolve`] runs infallibly
/// without rebuilding indices, re-invoking observation filters, or per-promise boxing.
pub struct CompiledGraph<A, V> {
    ids: Arc<[PromiseId]>,
    locs: Arc<[BodyLoc]>,
    fixed: Arc<[Arc<dyn Any + Send + Sync>]>,
    owners: Arc<[A]>,
    dep_metas: Vec<DepMeta<A>>,
    column_specs: Vec<ColumnSpec>,
    eval_steps: Vec<EvalStep<A, V>>,
    step_deps: Csr,
    strata: BTreeMap<PromiseId, usize>,
}

impl<A: Clone, V> Clone for CompiledGraph<A, V> {
    fn clone(&self) -> Self {
        Self {
            ids: Arc::clone(&self.ids),
            locs: Arc::clone(&self.locs),
            fixed: Arc::clone(&self.fixed),
            owners: Arc::clone(&self.owners),
            dep_metas: self.dep_metas.clone(),
            column_specs: self.column_specs.clone(),
            eval_steps: self.eval_steps.clone(),
            step_deps: self.step_deps.clone(),
            strata: self.strata.clone(),
        }
    }
}

impl<A: fmt::Debug, V> fmt::Debug for CompiledGraph<A, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledGraph")
            .field("len", &self.ids.len())
            .field("strata", &self.strata)
            .finish_non_exhaustive()
    }
}

impl<A, V> CompiledGraph<A, V> {
    /// Returns the number of compiled promises in this execution plan.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.dep_metas.len()
    }

    /// Returns `true` if this execution plan contains no promises.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.dep_metas.is_empty()
    }

    /// Returns the precomputed topological stratum ranks (`0` for root promises).
    #[inline]
    #[must_use]
    pub const fn strata(&self) -> &BTreeMap<PromiseId, usize> {
        &self.strata
    }

    #[inline]
    fn build_observed<'a, F>(
        &'a self,
        columns: &'a [Box<dyn BodyColumn>],
        promiser: &A,
        d_idx: u32,
        assess: &mut F,
    ) -> Option<Observed<'a, A, V>>
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        let d_i = to_usize(d_idx);
        let meta = self.dep_metas.get(d_i)?;
        let dep_owner = self.owners.get(d_i)?;
        let body = lookup_body(meta.loc, &self.fixed, columns);
        let dep_ref = meta.as_ref(dep_owner);
        let assessment = assess(promiser, dep_ref);
        Some(Observed {
            promise: dep_ref,
            body,
            assessment,
        })
    }

    fn eval_step<F>(
        &self,
        columns: &[Box<dyn BodyColumn>],
        promiser: &A,
        eval_into: &EvalIntoFn<A, V>,
        dep_slice: &[u32],
        staging: &mut dyn Any,
        assess: &mut F,
    ) -> bool
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        match dep_slice {
            [] => eval_into(&[], staging),
            &[d0] => {
                if let Some(o0) = self.build_observed(columns, promiser, d0, assess) {
                    eval_into(&[o0], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            &[d0, d1] => {
                if let (Some(o0), Some(o1)) = (
                    self.build_observed(columns, promiser, d0, assess),
                    self.build_observed(columns, promiser, d1, assess),
                ) {
                    eval_into(&[o0, o1], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            &[d0, d1, d2] => {
                if let (Some(o0), Some(o1), Some(o2)) = (
                    self.build_observed(columns, promiser, d0, assess),
                    self.build_observed(columns, promiser, d1, assess),
                    self.build_observed(columns, promiser, d2, assess),
                ) {
                    eval_into(&[o0, o1, o2], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            &[d0, d1, d2, d3] => {
                if let (Some(o0), Some(o1), Some(o2), Some(o3)) = (
                    self.build_observed(columns, promiser, d0, assess),
                    self.build_observed(columns, promiser, d1, assess),
                    self.build_observed(columns, promiser, d2, assess),
                    self.build_observed(columns, promiser, d3, assess),
                ) {
                    eval_into(&[o0, o1, o2, o3], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            many => {
                let mut obs_slice: Vec<Observed<'_, A, V>> = Vec::with_capacity(many.len());
                for &d_idx in many {
                    if let Some(obs) = self.build_observed(columns, promiser, d_idx, assess) {
                        obs_slice.push(obs);
                    }
                }
                eval_into(&obs_slice, staging)
            }
        }
    }

    /// Evaluates the pre-compiled acyclic graph infallibly under subjective observer-local
    /// assessment `assess(observer, promise) -> V`.
    #[must_use]
    pub fn resolve<F>(&self, mut assess: F) -> Resolved<A>
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        let k = self.column_specs.len();
        let mut columns: Vec<Box<dyn BodyColumn>> = Vec::with_capacity(k);
        let mut staging: Vec<Box<dyn Any + Send + Sync>> = Vec::with_capacity(k);
        for &spec in &self.column_specs {
            let (col, stage) = spec.alloc_pair();
            columns.push(col);
            staging.push(stage);
        }

        for (step, dep_slice) in self.eval_steps.iter().zip(self.step_deps.iter_slices()) {
            let Some(promiser) = self.owners.get(to_usize(step.owner_idx)) else {
                continue;
            };
            let col_i = to_usize(step.col_idx);
            let Some(stage) = staging.get_mut(col_i) else {
                continue;
            };
            let active = self.eval_step(
                &columns,
                promiser,
                &step.eval_into,
                dep_slice,
                stage.as_mut(),
                &mut assess,
            );
            if active && let Some(col) = columns.get_mut(col_i) {
                col.commit_slot(stage.as_mut(), to_usize(step.slot_idx));
            }
        }

        Resolved {
            ids: Arc::clone(&self.ids),
            locs: Arc::clone(&self.locs),
            fixed: Arc::clone(&self.fixed),
            columns,
            owners: Arc::clone(&self.owners),
            strata: self.strata.clone(),
        }
    }
}

impl<A> CompiledGraph<A, bool> {
    /// Resolves the pre-compiled graph infallibly under the optimistic assessment `α(_, _) = true`.
    #[must_use]
    pub fn resolve_optimistic(&self) -> Resolved<A> {
        self.resolve(|_, _| true)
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
            .is_some_and(|p| &p.promiser == observer || p.effective_scope().contains(observer))
    }

    /// Uniform epistemic visibility rule (`canObserve`): `observer` can observe and assess
    /// `promise` iff `observer` is in `promise`'s `scope` and no opaque boundary separates
    /// `observer` from `promise`'s promiser.
    #[must_use]
    pub fn can_observe(&self, observer: &A, promise: impl Into<PromiseId>) -> bool {
        self.promises.get(&promise.into()).is_some_and(|p| {
            (&p.promiser == observer || p.effective_scope().contains(observer))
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
        // Fast bilateral path: keep L1-hot `p.target` & 1-byte `polarity` ahead of cold `d.*` trees.
        if p.polarity != d.polarity && p.target.contains(b) && d.target.contains(a) {
            return d.scope.as_ref().is_none_or(|s| s.contains(a))
                && Containment::no_opaque_wall_with_cached(&ctx.chambers, a, ca, b);
        }
        // Superagent interior emergence (`a ≺⁺ b`): filter by cheap `d.scope` & O(1) chamber
        // BEFORE walking the containment forest in `is_strict_ancestor`.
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
        let Behavior::Computed { observes, .. } = &p.behavior else {
            return;
        };
        let a = &p.promiser;
        let ca = if ctx.chambers.is_empty() {
            None
        } else {
            ctx.chambers.get(a).copied().flatten()
        };
        let a_is_super = !ctx.superagents.is_empty() && ctx.superagents.contains(a);
        for d in self.promises.values() {
            if self.can_depend_with_cached(p, ca, a_is_super, d, ctx) && observes(d.as_ref()) {
                f(d);
            }
        }
    }

    /// Visits every directed dependency edge `(dep, promise)` using the dense CSR index
    /// and zero per-promise heap allocations.
    pub(crate) fn visit_all_dependencies<F>(&self, mut f: F)
    where
        F: FnMut(PromiseId, PromiseId),
    {
        if self.promises.is_empty() {
            return;
        }
        let idx = DenseIndex::build(&self.containment, &self.promises, true);
        let n = idx.promises.len();
        let mut seen_epoch = vec![0u32; n];
        let mut deps_buf: Vec<u32> = Vec::new();
        for (p_i, &p) in idx.promises.iter().enumerate() {
            let epoch = to_u32(p_i.saturating_add(1));
            idx.deps_into(to_u32(p_i), &mut seen_epoch, epoch, &mut deps_buf);
            for &d_idx in &deps_buf {
                if let Some(&dep) = idx.promises.get(to_usize(d_idx)) {
                    f(dep.id, p.id);
                }
            }
        }
    }

    /// Exact autonomy-, polarity-, target-, and boundary-guarded static dependencies of `promise`.
    #[must_use]
    pub fn dependencies_of(&self, promise: impl Into<PromiseId>) -> Vec<PromiseId> {
        let id = promise.into();
        let Some(p) = self.promises.get(&id) else {
            return Vec::new();
        };
        if matches!(p.behavior, Behavior::Fixed(_)) {
            return Vec::new();
        }
        let ctx = self.dep_context();
        let mut out = Vec::new();
        self.visit_deps_for(p, &ctx, |dep| out.push(dep.id));
        out
    }

    /// Runs static structural diagnostics across targets, scopes, opaque walls, and
    /// Burgess Complete Information (`arXiv:1505.01716v1` Def. L475).
    #[must_use]
    pub fn lint(&self) -> Vec<Diagnostic<A, PromiseId>> {
        if self.promises.is_empty() {
            return Vec::new();
        }
        let idx = DenseIndex::build(&self.containment, &self.promises, false);
        let mut out = Vec::new();
        let mut owned_buf: Vec<u32> = Vec::new();

        for (p_i, &p) in idx.promises.iter().enumerate() {
            let promiser = &p.promiser;
            let a_id = idx.promiser.get(p_i).copied().unwrap_or(u32::MAX);

            for t in &p.target {
                let t_id = idx.agent_id(t);
                if t_id.is_none() {
                    out.push(Diagnostic::UnknownAgent {
                        promise: p.id,
                        agent: t.clone(),
                    });
                }
                if let Some(explicit_scope) = &p.scope
                    && t != promiser
                    && !explicit_scope.contains(t)
                {
                    out.push(Diagnostic::TargetOutsideScope {
                        promise: p.id,
                        target: t.clone(),
                    });
                }
                if !idx.no_opaque_wall_opt(a_id, t_id) {
                    out.push(Diagnostic::TargetBehindOpaqueWall {
                        promise: p.id,
                        target: t.clone(),
                    });
                }
            }
            if let Some(explicit_scope) = &p.scope {
                for s in explicit_scope {
                    if !p.target.contains(s) && idx.agent_id(s).is_none() {
                        out.push(Diagnostic::UnknownAgent {
                            promise: p.id,
                            agent: s.clone(),
                        });
                    }
                }
            }

            // Complete Information: if `p` depends on another promise `d` by the SAME promiser,
            // every reachable target of `p` should be able to observe `d`.
            if p.target.is_empty() {
                continue;
            }
            let Behavior::Computed { observes, .. } = &p.behavior else {
                continue;
            };
            idx.owned_into(a_id, &mut owned_buf);
            for &d_idx in &owned_buf {
                if to_usize(d_idx) == p_i {
                    continue;
                }
                let Some(&dep) = idx.promises.get(to_usize(d_idx)) else {
                    continue;
                };
                if !observes(dep.as_ref()) {
                    continue;
                }
                for t in &p.target {
                    if !idx.no_opaque_wall_agent(a_id, t) {
                        continue;
                    }
                    let target_sees_dep = t == &dep.promiser || dep.effective_scope().contains(t);
                    if !target_sees_dep {
                        out.push(Diagnostic::IncompleteInformation {
                            promise: p.id,
                            dependency: dep.id,
                            blind_target: t.clone(),
                        });
                    }
                }
            }
        }

        out
    }

    fn stratify_dense(
        &self,
        keep_deps: bool,
    ) -> Result<DenseStratification<'_, A, V>, CycleError<PromiseId>> {
        let idx = DenseIndex::build(&self.containment, &self.promises, true);
        let n = idx.promises.len();
        if n == 0 {
            return Ok(DenseStratification {
                index: idx,
                ranks: Vec::new(),
                deps: Csr::empty(),
            });
        }

        let mut in_deg = vec![0u32; n];
        let mut rev_edges: Vec<(u32, u32)> = Vec::with_capacity(n.saturating_mul(2));
        let mut dep_offsets = if keep_deps {
            let mut v = Vec::with_capacity(n.saturating_add(1));
            v.push(0usize);
            v
        } else {
            Vec::new()
        };
        let mut dep_data: Vec<u32> = if keep_deps {
            Vec::with_capacity(n.saturating_mul(2))
        } else {
            Vec::new()
        };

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
            if keep_deps {
                dep_data.extend_from_slice(&deps_buf);
                dep_offsets.push(dep_data.len());
            }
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
                .filter_map(|(i, &deg)| {
                    (deg > 0)
                        .then(|| idx.promises.get(i).map(|p| p.id))
                        .flatten()
                })
                .collect();
            return Err(CycleError { cycle });
        }

        let deps = if keep_deps {
            Csr::from_raw(dep_offsets, dep_data)
        } else {
            Csr::empty()
        };

        Ok(DenseStratification {
            index: idx,
            ranks,
            deps,
        })
    }

    /// Computes minimal acyclic topological stratum ranks via Kahn's algorithm.
    ///
    /// Every dependency `d ∈ deps(p)` receives `rank(d) < rank(p)`.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the observation dependency graph contains any causal cycle.
    pub fn stratify(&self) -> Result<BTreeMap<PromiseId, usize>, CycleError<PromiseId>> {
        let DenseStratification { index, ranks, .. } = self.stratify_dense(false)?;
        let mut strata = BTreeMap::new();
        for (p, &rank) in index.promises.iter().zip(&ranks) {
            strata.insert(p.id, rank);
        }
        Ok(strata)
    }

    #[inline]
    fn build_observed<'a, F>(
        index: &DenseIndex<'a, A, V>,
        locs: &[BodyLoc],
        fixed: &'a [Arc<dyn Any + Send + Sync>],
        columns: &'a [Box<dyn BodyColumn>],
        promiser: &A,
        d_idx: u32,
        assess: &mut F,
    ) -> Option<Observed<'a, A, V>>
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        let d_i = to_usize(d_idx);
        let &dep = index.promises.get(d_i)?;
        let loc = locs.get(d_i).copied()?;
        let body = lookup_body(loc, fixed, columns);
        let dep_ref = dep.as_ref();
        let assessment = assess(promiser, dep_ref);
        Some(Observed {
            promise: dep_ref,
            body,
            assessment,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_step<F>(
        index: &DenseIndex<'_, A, V>,
        locs: &[BodyLoc],
        fixed: &[Arc<dyn Any + Send + Sync>],
        columns: &[Box<dyn BodyColumn>],
        promiser: &A,
        eval_into: &EvalIntoFn<A, V>,
        dep_slice: &[u32],
        staging: &mut dyn Any,
        assess: &mut F,
    ) -> bool
    where
        F: FnMut(&A, PromiseRef<'_, A>) -> V,
    {
        match dep_slice {
            [] => eval_into(&[], staging),
            &[d0] => {
                if let Some(o0) =
                    Self::build_observed(index, locs, fixed, columns, promiser, d0, assess)
                {
                    eval_into(&[o0], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            &[d0, d1] => {
                if let (Some(o0), Some(o1)) = (
                    Self::build_observed(index, locs, fixed, columns, promiser, d0, assess),
                    Self::build_observed(index, locs, fixed, columns, promiser, d1, assess),
                ) {
                    eval_into(&[o0, o1], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            &[d0, d1, d2] => {
                if let (Some(o0), Some(o1), Some(o2)) = (
                    Self::build_observed(index, locs, fixed, columns, promiser, d0, assess),
                    Self::build_observed(index, locs, fixed, columns, promiser, d1, assess),
                    Self::build_observed(index, locs, fixed, columns, promiser, d2, assess),
                ) {
                    eval_into(&[o0, o1, o2], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            &[d0, d1, d2, d3] => {
                if let (Some(o0), Some(o1), Some(o2), Some(o3)) = (
                    Self::build_observed(index, locs, fixed, columns, promiser, d0, assess),
                    Self::build_observed(index, locs, fixed, columns, promiser, d1, assess),
                    Self::build_observed(index, locs, fixed, columns, promiser, d2, assess),
                    Self::build_observed(index, locs, fixed, columns, promiser, d3, assess),
                ) {
                    eval_into(&[o0, o1, o2, o3], staging)
                } else {
                    eval_into(&[], staging)
                }
            }
            many => {
                let mut obs_slice: Vec<Observed<'_, A, V>> = Vec::with_capacity(many.len());
                for &d_idx in many {
                    if let Some(obs) =
                        Self::build_observed(index, locs, fixed, columns, promiser, d_idx, assess)
                    {
                        obs_slice.push(obs);
                    }
                }
                eval_into(&obs_slice, staging)
            }
        }
    }

    /// Assigns dense [`BodyLoc`]s and batched topological order `(rank, eval_type_id, p_i)`
    /// across fixed and computed promises for zero-per-promise-allocation column evaluation.
    fn plan_columns(promises: &[&ErasedPromise<A, V>], ranks: &[usize]) -> ColumnPlan<A, V> {
        let n = promises.len();
        let mut planner = ColumnPlanner::new();
        let mut locs = vec![BodyLoc::Fixed(0); n];
        let mut computed_keys: Vec<(usize, TypeId, u32)> = Vec::with_capacity(n);

        for (p_i, (&p, &rank)) in promises.iter().zip(ranks).enumerate() {
            match &p.behavior {
                Behavior::Fixed(val) => {
                    if let Some(slot) = locs.get_mut(p_i) {
                        *slot = planner.add_fixed(Arc::clone(val));
                    }
                }
                Behavior::Computed { eval_type_id, .. } => {
                    computed_keys.push((rank, *eval_type_id, to_u32(p_i)));
                }
            }
        }

        // Batch identical closure types within each stratum for BTB & L1i/L1d locality
        // (valid under `stratification_independent`: every dep has strictly smaller `rank`).
        computed_keys.sort_unstable();

        let mut eval_steps = Vec::with_capacity(computed_keys.len());
        for (_, _, p_u32) in computed_keys {
            let p_i = to_usize(p_u32);
            let Some(&p) = promises.get(p_i) else {
                continue;
            };
            if let Behavior::Computed {
                eval_into,
                make_pair,
                ..
            } = &p.behavior
            {
                let loc = planner.add_computed(p.body_type_id, *make_pair);
                if let Some(slot) = locs.get_mut(p_i) {
                    *slot = loc;
                }
                if let BodyLoc::Column { col, slot } = loc {
                    eval_steps.push(EvalStep {
                        owner_idx: p_u32,
                        col_idx: col,
                        slot_idx: slot,
                        eval_into: Arc::clone(eval_into),
                    });
                }
            }
        }

        ColumnPlan {
            locs,
            fixed: planner.fixed,
            specs: planner.specs,
            eval_steps,
        }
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
        let DenseStratification { index, ranks, deps } = self.stratify_dense(true)?;
        let n = index.promises.len();
        let order = stratum_order(&ranks);

        // One-shot linear planning: zero `TypeId` sort, zero `EvalStep` vec, zero `Arc::clone` of eval closures.
        let mut planner = ColumnPlanner::new();
        let mut locs = vec![BodyLoc::Fixed(0); n];
        for (p_i, &p) in index.promises.iter().enumerate() {
            if let Some(slot) = locs.get_mut(p_i) {
                *slot = match &p.behavior {
                    Behavior::Fixed(val) => planner.add_fixed(Arc::clone(val)),
                    Behavior::Computed { make_pair, .. } => {
                        planner.add_computed(p.body_type_id, *make_pair)
                    }
                };
            }
        }

        let k = planner.specs.len();
        let mut columns: Vec<Box<dyn BodyColumn>> = Vec::with_capacity(k);
        let mut staging: Vec<Box<dyn Any + Send + Sync>> = Vec::with_capacity(k);
        for &spec in &planner.specs {
            let (col, stage) = spec.alloc_pair();
            columns.push(col);
            staging.push(stage);
        }

        for p_u32 in order {
            let p_i = to_usize(p_u32);
            let Some(&p) = index.promises.get(p_i) else {
                continue;
            };
            let Behavior::Computed { eval_into, .. } = &p.behavior else {
                continue;
            };
            let Some(BodyLoc::Column { col, slot }) = locs.get(p_i).copied() else {
                continue;
            };
            let col_i = to_usize(col);
            let Some(stage) = staging.get_mut(col_i) else {
                continue;
            };
            let active = Self::eval_step(
                &index,
                &locs,
                &planner.fixed,
                &columns,
                &p.promiser,
                eval_into,
                deps.slice(p_u32),
                stage.as_mut(),
                &mut assess,
            );
            if active && let Some(c) = columns.get_mut(col_i) {
                c.commit_slot(stage.as_mut(), to_usize(slot));
            }
        }

        let ids: Arc<[PromiseId]> = index.promises.iter().map(|p| p.id).collect();
        let owners: Arc<[A]> = index.promises.iter().map(|p| p.promiser.clone()).collect();
        let mut strata = BTreeMap::new();
        for (&p, &rank) in index.promises.iter().zip(&ranks) {
            strata.insert(p.id, rank);
        }

        Ok(Resolved {
            ids,
            locs: Arc::from(locs),
            fixed: Arc::from(planner.fixed),
            columns,
            owners,
            strata,
        })
    }

    /// Compiles this promise graph into an immutable, acyclic [`CompiledGraph<A, V>`]
    /// execution plan for fast repeated [`CompiledGraph::resolve`] sweeps.
    ///
    /// Performs dependency discovery, opaque-chamber validation, and topological
    /// stratification once so subsequent sweeps execute infallibly with zero graph
    /// re-indexing, zero observation-filter re-evaluation, and typed column storage.
    ///
    /// # Errors
    /// Returns [`CycleError`] if the graph contains a causal dependency cycle.
    pub fn compile(&self) -> Result<CompiledGraph<A, V>, CycleError<PromiseId>> {
        let DenseStratification { index, ranks, deps } = self.stratify_dense(true)?;
        let ColumnPlan {
            locs,
            fixed,
            specs: column_specs,
            eval_steps,
        } = Self::plan_columns(&index.promises, &ranks);

        // Repack dependency lists sequentially by `step_idx` for linear L1d streaming.
        let mut step_dep_offsets = Vec::with_capacity(eval_steps.len().saturating_add(1));
        step_dep_offsets.push(0usize);
        let mut step_dep_data = Vec::with_capacity(eval_steps.len().saturating_mul(2));
        for step in &eval_steps {
            step_dep_data.extend_from_slice(deps.slice(step.owner_idx));
            step_dep_offsets.push(step_dep_data.len());
        }
        let step_deps = Csr::from_raw(step_dep_offsets, step_dep_data);

        let ids: Arc<[PromiseId]> = index.promises.iter().map(|p| p.id).collect();
        let owners: Arc<[A]> = index.promises.iter().map(|p| p.promiser.clone()).collect();
        let mut dep_metas = Vec::with_capacity(index.promises.len());
        let mut strata = BTreeMap::new();
        for ((&p, &rank), &loc) in index.promises.iter().zip(&ranks).zip(&locs) {
            strata.insert(p.id, rank);
            dep_metas.push(DepMeta {
                id: p.id,
                loc,
                polarity: p.polarity,
                target: p.target.clone(),
                scope: p.scope.clone(),
                body_type_id: p.body_type_id,
            });
        }

        Ok(CompiledGraph {
            ids,
            locs: Arc::from(locs),
            fixed: Arc::from(fixed),
            owners,
            dep_metas,
            column_specs,
            eval_steps,
            step_deps,
            strata,
        })
    }
}

/// Stable counting sort producing promise indices grouped by ascending stratum rank
/// (and ascending `PromiseId` within each stratum) using at most two flat allocations.
fn stratum_order(ranks: &[usize]) -> Vec<u32> {
    let n = ranks.len();
    if n == 0 {
        return Vec::new();
    }
    let max_rank = ranks.iter().copied().max().unwrap_or(0);
    if max_rank == 0 {
        return (0..n).map(to_u32).collect();
    }
    let mut offsets = vec![0usize; max_rank.saturating_add(2)];
    for &r in ranks {
        if let Some(slot) = offsets.get_mut(r.saturating_add(1)) {
            *slot = slot.saturating_add(1);
        }
    }
    let mut running = 0usize;
    for slot in &mut offsets {
        running = running.saturating_add(*slot);
        *slot = running;
    }
    let mut order = vec![0u32; n];
    for (p_i, &r) in ranks.iter().enumerate() {
        if let Some(pos) = offsets.get_mut(r) {
            if let Some(dst) = order.get_mut(*pos) {
                *dst = to_u32(p_i);
            }
            *pos = pos.saturating_add(1);
        }
    }
    order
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
