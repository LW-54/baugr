//! Pure Unified Promise Theory algebra (`baugr` v0.5).
//!
//! Models exact Bergstra–Burgess 4-tuple promises (`⟨promiser, target, body|C, σ⟩` + `id`),
//! 2 irreducible local observations (`Obs::Promise`, `Obs::Bindings`), flat counting
//! conditions (`Cond`), unified 3-variant specifications (`Spec::Fixed`,
//! `Spec::Conditional`, `Spec::Derived`), observer-local assessments `α(a, π)`, and
//! O(1) Opaque-Chamber dressed superagents.
//!
//! Derived directly from Bergstra & Burgess (`arXiv:0810.3294v5`, `1401.3381v1`,
//! `1411.5563`, `1505.01716v1`, `1608.02193`, `2606.08552v1`) and mirrored 1:1
//! by `lean/Baugr/Promise.lean`.

mod cond;
mod hierarchy;
mod resolve;
mod system;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::convert::Infallible;
use core::fmt;
use core::marker::PhantomData;

pub use cond::{Cond, Obs};
pub use hierarchy::HierarchyError;
pub use system::PromiseSystem;

/// Mutual-information pairing between an offered promise body (`+b`) and an
/// accepted/used demand body (`-b`) (`arXiv:1411.5563` L2289, `arXiv:2606.08552v1` L616).
///
/// Returning `Some(m)` signifies non-empty overlap `b₁ ∩ b₂ = m`; returning
/// `None` signifies incompatibility.
pub trait BodyAlgebra {
    /// Body type of an offer promise (`+b`).
    type Offer;
    /// Body type of an acceptance/use promise (`-b`).
    type Use;
    /// Effective bound overlap `b₁ ∩ b₂` (use `()` for pure boolean compatibility).
    type Overlap;

    /// Computes the effective overlap `b₁ ∩ b₂` when `use_` accepts `offer`.
    fn overlap(&self, offer: &Self::Offer, use_: &Self::Use) -> Option<Self::Overlap>;
}

/// Read-only view of either a statically known body (`Fixed` / `Conditional`) or a
/// value-derived rule (`Derived`), passed to [`DeriveAlgebra::may_overlap`] for
/// conservative static channel compatibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecRef<'a, T, R = Infallible> {
    /// Statically known constant offer/use payload.
    Fixed(&'a T),
    /// Value-derived offer/use rule.
    Derived(&'a R),
}

/// Optional extension of [`BodyAlgebra`] for value-derived promises (`±f(obs)`,
/// `arXiv:1505.01716v1` §4.1).
///
/// Automatically implemented for `R = Infallible` on every [`BodyAlgebra`], so
/// purely static systems need zero extra trait implementations.
pub trait DeriveAlgebra<A, P, R>: BodyAlgebra {
    /// Derives a concrete offer body from frozen lower-stratum local observations,
    /// returning `None` to leave the promise unquenched.
    fn derive_offer(&self, _rule: &R, _obs: &LocalView<'_, A, P, Self>) -> Option<Self::Offer> {
        None
    }

    /// Derives a concrete acceptance/use body from frozen lower-stratum local observations,
    /// returning `None` to leave the promise unquenched.
    fn derive_use(&self, _rule: &R, _obs: &LocalView<'_, A, P, Self>) -> Option<Self::Use> {
        None
    }

    /// Optional conservative static channel compatibility filter between an offer
    /// specification and a use specification when at least one endpoint is derived.
    ///
    /// Defaults to `true`. Because runtime overlap gates on static compatibility,
    /// all Lean 4 universal laws remain 100% sound for any implementation.
    fn may_overlap(
        &self,
        _offer: SpecRef<'_, Self::Offer, R>,
        _use_: SpecRef<'_, Self::Use, R>,
    ) -> bool {
        true
    }
}

impl<A, P, D: BodyAlgebra> DeriveAlgebra<A, P, Infallible> for D {}

/// Convenience [`BodyAlgebra`] wrapper for symmetric meet-semilattice bodies
/// where `Offer = Use = Overlap = B` (exact Burgess `+b / -b` notation).
pub struct SymmetricMeet<B, F> {
    meet: F,
    _body: PhantomData<fn(&B, &B) -> Option<B>>,
}

impl<B, F> SymmetricMeet<B, F> {
    /// Wraps a symmetric meet function `(&B, &B) -> Option<B>` as a [`BodyAlgebra`].
    #[must_use]
    pub const fn new(meet: F) -> Self {
        Self {
            meet,
            _body: PhantomData,
        }
    }
}

impl<B, F: Clone> Clone for SymmetricMeet<B, F> {
    fn clone(&self) -> Self {
        Self {
            meet: self.meet.clone(),
            _body: PhantomData,
        }
    }
}

impl<B, F: Copy> Copy for SymmetricMeet<B, F> {}

impl<B, F: fmt::Debug> fmt::Debug for SymmetricMeet<B, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SymmetricMeet").field(&self.meet).finish()
    }
}

impl<B, F> BodyAlgebra for SymmetricMeet<B, F>
where
    F: Fn(&B, &B) -> Option<B>,
{
    type Offer = B;
    type Use = B;
    type Overlap = B;

    fn overlap(&self, offer: &B, use_: &B) -> Option<B> {
        (self.meet)(offer, use_)
    }
}

/// Unified polarity and typed payload (`ADR-0018` A1).
///
/// Polarity lives exclusively here; illegal polarity/body mismatches are
/// structurally unrepresentable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Body<O, U> {
    /// `+b`: offer / assertion promise made by the promiser.
    Offer(O),
    /// `-b`: acceptance / use promise made by the consumer.
    Use(U),
}

/// Unified 3-variant body specification living directly inside [`Body`]
/// (matching Bergstra & Burgess's `±b`, `±b | C`, and `±f(obs)`).
///
/// - [`Spec::Fixed`]: unconditional static promise (zero condition overhead, stratum 0).
/// - [`Spec::Conditional`]: static conditional promise (`±b | C`, supports monotone positive cycles).
/// - [`Spec::Derived`]: value-derived promise (`±f(obs) -> Option<T>`, strict lower strata,
///   eliminates duplicating `Obs` and `Cond`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Spec<P, T, R = Infallible> {
    /// Unconditional static offer or acceptance payload (`+b` / `-b`).
    Fixed(T),
    /// Conditional static offer or acceptance payload (`+b | C` / `-b | C`).
    Conditional {
        /// Concrete payload emitted when `cond` holds.
        value: T,
        /// Flat counting/threshold condition formula over [`Obs`].
        cond: Cond<P>,
    },
    /// Value-derived payload computed strictly from deduplicated local observations (`+f(obs)` / `-f(obs)`).
    Derived {
        /// Deduplicated canonical set of autonomy-grounded local observations read by `rule`.
        obs: BTreeSet<Obs<P>>,
        /// Domain-defined pure-data derivation rule value.
        rule: R,
    },
}

impl<P, T, R> Spec<P, T, R> {
    /// Borrows this specification as a lightweight [`SpecRef`].
    #[must_use]
    pub const fn as_ref(&self) -> SpecRef<'_, T, R> {
        match self {
            Self::Fixed(v) | Self::Conditional { value: v, .. } => SpecRef::Fixed(v),
            Self::Derived { rule, .. } => SpecRef::Derived(rule),
        }
    }

    /// Returns `true` if this specification is value-derived (`±f(obs)`).
    #[must_use]
    pub const fn is_derived(&self) -> bool {
        matches!(self, Self::Derived { .. })
    }

    /// Returns `true` if this specification is static unconditional (`±b`).
    #[must_use]
    pub const fn is_fixed(&self) -> bool {
        matches!(self, Self::Fixed(_))
    }

    /// Returns the condition formula if this specification is [`Spec::Conditional`].
    #[must_use]
    pub const fn cond(&self) -> Option<&Cond<P>> {
        match self {
            Self::Conditional { cond, .. } => Some(cond),
            Self::Fixed(_) | Self::Derived { .. } => None,
        }
    }
}

/// Shorthand for a resolved [`Body`] parameterized by a [`BodyAlgebra`].
pub type AlgebraBody<D> = Body<<D as BodyAlgebra>::Offer, <D as BodyAlgebra>::Use>;

/// Shorthand for a [`Promise`] parameterized by a [`BodyAlgebra`] and derivation rule `R`.
pub type AlgebraPromise<A, P, D, R = Infallible> =
    Promise<A, P, <D as BodyAlgebra>::Offer, <D as BodyAlgebra>::Use, R>;

/// A visible kept opposite-polarity partner binding observed via [`Obs::Bindings`]
/// inside a [`LocalView`].
pub struct ObservedBinding<'a, A, P, D: BodyAlgebra + ?Sized> {
    /// Identifier of the promiser's own promise (`Offer` or `Use`) that bound to `partner_id`.
    pub own_id: &'a P,
    /// Identifier of the visible kept partner promise (opposite polarity to `own_id`).
    pub partner_id: &'a P,
    /// Autonomous agent that made `partner_id`.
    pub partner_agent: &'a A,
    /// Resolved body of the partner promise (`Body::Offer` if `own_id` is `Use`, `Body::Use` if `own_id` is `Offer`).
    pub partner_body: &'a AlgebraBody<D>,
    /// Effective mutual-information overlap `offer ∩ use`.
    pub overlap: D::Overlap,
}

impl<A, P, D> fmt::Debug for ObservedBinding<'_, A, P, D>
where
    A: fmt::Debug,
    P: fmt::Debug,
    D: BodyAlgebra + ?Sized,
    D::Offer: fmt::Debug,
    D::Use: fmt::Debug,
    D::Overlap: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ObservedBinding")
            .field("own_id", &self.own_id)
            .field("partner_id", &self.partner_id)
            .field("partner_agent", &self.partner_agent)
            .field("partner_body", &self.partner_body)
            .field("overlap", &self.overlap)
            .finish()
    }
}

impl<A, P, D> PartialEq for ObservedBinding<'_, A, P, D>
where
    A: PartialEq,
    P: PartialEq,
    D: BodyAlgebra + ?Sized,
    D::Offer: PartialEq,
    D::Use: PartialEq,
    D::Overlap: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.own_id == other.own_id
            && self.partner_id == other.partner_id
            && self.partner_agent == other.partner_agent
            && self.partner_body == other.partner_body
            && self.overlap == other.overlap
    }
}

impl<A, P, D> Eq for ObservedBinding<'_, A, P, D>
where
    A: Eq,
    P: Eq,
    D: BodyAlgebra + ?Sized,
    D::Offer: Eq,
    D::Use: Eq,
    D::Overlap: Eq,
{
}

/// Restricted deduplicated 2-field autonomy-grounded observation snapshot handed to [`DeriveAlgebra`].
///
/// Mirrors Lean's `LocalObs` 1:1: only values explicitly declared in the promise's
/// canonical `BTreeSet<Obs<P>>` and passing boundary, chamber, scope, and local
/// assessment `α(promiser, _)` checks appear here—each at most once.
pub struct LocalView<'a, A, P, D: BodyAlgebra + ?Sized> {
    pub(crate) promises: Vec<(&'a P, &'a A, &'a AlgebraBody<D>)>,
    pub(crate) bindings: Vec<ObservedBinding<'a, A, P, D>>,
}

impl<A, P, D> fmt::Debug for LocalView<'_, A, P, D>
where
    A: fmt::Debug,
    P: fmt::Debug,
    D: BodyAlgebra + ?Sized,
    D::Offer: fmt::Debug,
    D::Use: fmt::Debug,
    D::Overlap: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalView")
            .field("promises", &self.promises)
            .field("bindings", &self.bindings)
            .finish()
    }
}

impl<'a, A, P, D: BodyAlgebra + ?Sized> LocalView<'a, A, P, D> {
    /// All observed boundary promises `(promise_id, promiser, body)` from [`Obs::Promise`],
    /// in canonical order.
    #[must_use]
    pub fn promises(&self) -> &[(&'a P, &'a A, &'a AlgebraBody<D>)] {
        &self.promises
    }

    /// All observed visible kept partner bindings from [`Obs::Bindings`], in canonical order.
    #[must_use]
    pub fn bindings(&self) -> &[ObservedBinding<'a, A, P, D>] {
        &self.bindings
    }

    /// Looks up an observed boundary promise `(promiser, body)` by identifier.
    #[must_use]
    pub fn promise<Q: ?Sized + Eq>(&self, id: &Q) -> Option<(&'a A, &'a AlgebraBody<D>)>
    where
        P: Borrow<Q>,
    {
        self.promises
            .iter()
            .find(|(p, _, _)| (*p).borrow() == id)
            .map(|(_, a, b)| (*a, *b))
    }

    /// Looks up an observed boundary offer `(promiser, offer)` by identifier.
    #[must_use]
    pub fn offer<Q: ?Sized + Eq>(&self, id: &Q) -> Option<(&'a A, &'a D::Offer)>
    where
        P: Borrow<Q>,
    {
        match self.promise(id) {
            Some((a, Body::Offer(o))) => Some((a, o)),
            _ => None,
        }
    }

    /// Looks up an observed boundary use `(promiser, use_body)` by identifier.
    #[must_use]
    pub fn use_body<Q: ?Sized + Eq>(&self, id: &Q) -> Option<(&'a A, &'a D::Use)>
    where
        P: Borrow<Q>,
    {
        match self.promise(id) {
            Some((a, Body::Use(u))) => Some((a, u)),
            _ => None,
        }
    }

    /// Iterates over visible kept partner bindings attached to the promiser's own promise `own_id`.
    pub fn bindings_of<'s, Q: ?Sized + Eq>(
        &'s self,
        own_id: &'s Q,
    ) -> impl Iterator<Item = &'s ObservedBinding<'a, A, P, D>> + 's
    where
        P: Borrow<Q>,
    {
        self.bindings
            .iter()
            .filter(move |entry| entry.own_id.borrow() == own_id)
    }
}

/// Set of agents used for promisee targeting (`target`) and explicit witness visibility (`scope`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AgentSet<A> {
    /// All agents in the system (`*` / universal scope in Burgess's notation).
    All,
    /// Explicit finite set of agents.
    Set(BTreeSet<A>),
}

impl<A: Ord> AgentSet<A> {
    /// Returns `true` if agent `a` belongs to this set.
    #[must_use]
    pub fn contains<Q: ?Sized + Ord>(&self, a: &Q) -> bool
    where
        A: Borrow<Q>,
    {
        match self {
            Self::All => true,
            Self::Set(s) => s.contains(a),
        }
    }

    /// Constructs a singleton agent set `{a}`.
    #[must_use]
    pub fn single(a: A) -> Self {
        let mut s = BTreeSet::new();
        s.insert(a);
        Self::Set(s)
    }

    /// Constructs an agent set from any iterator.
    #[must_use]
    pub fn of<I: IntoIterator<Item = A>>(iter: I) -> Self {
        Self::Set(iter.into_iter().collect())
    }

    /// Constructs the empty agent set.
    #[must_use]
    pub const fn empty() -> Self {
        Self::Set(BTreeSet::new())
    }
}

/// Witness observability scope `σ` on a [`Promise`] (`arXiv:0810.3294v5` §3.2).
///
/// [`Scope::Default`] equals `target ∪ {promiser}` with zero cloning or heap allocation;
/// [`Scope::Explicit`] widens visibility to third-party witnesses (for Complete Information)
/// or narrows it (for silent/passive listeners).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Scope<A> {
    /// Default witness scope: `target ∪ {promiser}` (zero extra allocation).
    #[default]
    Default,
    /// Explicit custom witness set `σ` (effective scope always retains `promiser`).
    Explicit(AgentSet<A>),
}

/// Exact Bergstra–Burgess 4-tuple directed promise `⟨promiser, target, bodySpec, σ⟩`
/// with unique identifier `id`.
///
/// Separates promisee `target` from witness observability `scope` (`arXiv:0810.3294v5`
/// L722, `arXiv:1401.3381v1` L663) and unifies polarity, static/conditional activation,
/// and value-derivation inside `body: Body<Spec<P, O, R>, Spec<P, U, R>>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Promise<A, P, O, U, R = Infallible> {
    /// Unique identifier of this promise.
    pub id: P,
    /// Autonomous promiser agent.
    pub promiser: A,
    /// Intended promisee(s).
    pub target: AgentSet<A>,
    /// Witness observability scope `σ` (defaults to `target ∪ {promiser}`).
    pub scope: Scope<A>,
    /// Polarity (`Offer` / `Use`) paired with unified `Fixed` / `Conditional` / `Derived` body specification.
    pub body: Body<Spec<P, O, R>, Spec<P, U, R>>,
}

impl<A: Ord, P, O, U, R> Promise<A, P, O, U, R> {
    /// Creates an unconditional static offer promise (`+b`) with default scope `target ∪ {promiser}`.
    #[must_use]
    pub const fn offer(id: P, promiser: A, target: AgentSet<A>, value: O) -> Self {
        Self {
            id,
            promiser,
            target,
            scope: Scope::Default,
            body: Body::Offer(Spec::Fixed(value)),
        }
    }

    /// Creates an unconditional static acceptance/use promise (`-b`) with default scope `target ∪ {promiser}`.
    #[must_use]
    pub const fn accept(id: P, promiser: A, target: AgentSet<A>, value: U) -> Self {
        Self {
            id,
            promiser,
            target,
            scope: Scope::Default,
            body: Body::Use(Spec::Fixed(value)),
        }
    }

    /// Creates a conditional static offer promise (`+b | cond`) with default scope `target ∪ {promiser}`.
    #[must_use]
    pub const fn offer_when(
        id: P,
        promiser: A,
        target: AgentSet<A>,
        value: O,
        cond: Cond<P>,
    ) -> Self {
        Self {
            id,
            promiser,
            target,
            scope: Scope::Default,
            body: Body::Offer(Spec::Conditional { value, cond }),
        }
    }

    /// Creates a conditional static acceptance/use promise (`-b | cond`) with default scope `target ∪ {promiser}`.
    #[must_use]
    pub const fn accept_when(
        id: P,
        promiser: A,
        target: AgentSet<A>,
        value: U,
        cond: Cond<P>,
    ) -> Self {
        Self {
            id,
            promiser,
            target,
            scope: Scope::Default,
            body: Body::Use(Spec::Conditional { value, cond }),
        }
    }

    /// Creates a value-derived offer promise (`+f(obs)`) whose effective body is computed
    /// strictly from deduplicated declared local observations `obs` via `rule`.
    #[must_use]
    pub fn derive_offer(
        id: P,
        promiser: A,
        target: AgentSet<A>,
        obs: impl IntoIterator<Item = Obs<P>>,
        rule: R,
    ) -> Self
    where
        P: Ord,
    {
        Self {
            id,
            promiser,
            target,
            scope: Scope::Default,
            body: Body::Offer(Spec::Derived {
                obs: obs.into_iter().collect(),
                rule,
            }),
        }
    }

    /// Creates a value-derived acceptance/use promise (`-f(obs)`) whose effective body is
    /// computed strictly from deduplicated declared local observations `obs` via `rule`.
    #[must_use]
    pub fn derive_use(
        id: P,
        promiser: A,
        target: AgentSet<A>,
        obs: impl IntoIterator<Item = Obs<P>>,
        rule: R,
    ) -> Self
    where
        P: Ord,
    {
        Self {
            id,
            promiser,
            target,
            scope: Scope::Default,
            body: Body::Use(Spec::Derived {
                obs: obs.into_iter().collect(),
                rule,
            }),
        }
    }

    /// Overrides the witness observability scope `σ` (effective scope always retains `promiser`).
    #[must_use]
    pub fn with_scope(mut self, scope: AgentSet<A>) -> Self {
        self.scope = Scope::Explicit(scope);
        self
    }

    /// Returns `true` if `obs` can observe this promise (`obs == promiser` or `obs ∈ σ`).
    #[must_use]
    pub fn in_scope<Q: ?Sized + Ord>(&self, obs: &Q) -> bool
    where
        A: Borrow<Q>,
    {
        if self.promiser.borrow() == obs {
            return true;
        }
        match &self.scope {
            Scope::Default => self.target.contains(obs),
            Scope::Explicit(s) => s.contains(obs),
        }
    }

    /// Returns `true` if this promise is a positive offer (`+`).
    #[must_use]
    pub const fn is_offer(&self) -> bool {
        matches!(self.body, Body::Offer(_))
    }

    /// Returns `true` if this promise is a negative acceptance/use (`-`).
    #[must_use]
    pub const fn is_use(&self) -> bool {
        matches!(self.body, Body::Use(_))
    }

    /// Returns `true` if this promise is static unconditional (`±b`).
    #[must_use]
    pub const fn is_fixed(&self) -> bool {
        match &self.body {
            Body::Offer(sp) => sp.is_fixed(),
            Body::Use(sp) => sp.is_fixed(),
        }
    }

    /// Returns `true` if this promise computes its body dynamically via [`DeriveAlgebra`].
    #[must_use]
    pub const fn is_derived(&self) -> bool {
        match &self.body {
            Body::Offer(sp) => sp.is_derived(),
            Body::Use(sp) => sp.is_derived(),
        }
    }

    /// Returns the condition formula if this promise is [`Spec::Conditional`].
    #[must_use]
    pub const fn cond(&self) -> Option<&Cond<P>> {
        match &self.body {
            Body::Offer(sp) => sp.cond(),
            Body::Use(sp) => sp.cond(),
        }
    }

    /// Iterates over the canonical deduplicated [`Obs`] entries for a [`Spec::Derived`] promise
    /// (empty for `Fixed` and `Conditional` promises).
    pub fn obs(&self) -> impl Iterator<Item = &Obs<P>> {
        let set = match &self.body {
            Body::Offer(Spec::Derived { obs, .. }) | Body::Use(Spec::Derived { obs, .. }) => {
                Some(obs)
            }
            Body::Offer(Spec::Fixed(_) | Spec::Conditional { .. })
            | Body::Use(Spec::Fixed(_) | Spec::Conditional { .. }) => None,
        };
        set.into_iter().flat_map(BTreeSet::iter)
    }
}

impl<A: Ord, P, O, U> Promise<A, P, O, U, Infallible> {
    /// Ergonomic builder shorthand for purely static systems (`R = Infallible`),
    /// upgrading a static promise into a conditional promise (`±b | cond`).
    ///
    /// Statically guaranteed total because `Spec::Derived` is uninhabited when `R = Infallible`.
    /// For rule-bearing systems (`R != Infallible`), use [`Promise::offer_when`] /
    /// [`Promise::accept_when`] so conditions can never be silently attached to derived promises.
    #[must_use]
    pub fn when(mut self, cond: Cond<P>) -> Self {
        self.body = match self.body {
            Body::Offer(Spec::Fixed(value) | Spec::Conditional { value, .. }) => {
                Body::Offer(Spec::Conditional { value, cond })
            }
            Body::Use(Spec::Fixed(value) | Spec::Conditional { value, .. }) => {
                Body::Use(Spec::Conditional { value, cond })
            }
            Body::Offer(Spec::Derived { rule, .. }) | Body::Use(Spec::Derived { rule, .. }) => {
                match rule {}
            }
        };
        self
    }
}

/// An active cooperative binding between a quenched offer and a quenched acceptance
/// with their non-empty mutual-information overlap `b₁ ∩ b₂`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding<A, P, M> {
    /// Identifier of the offering (`+`) promise.
    pub offer_id: P,
    /// Identifier of the accepting (`-`) promise.
    pub use_id: P,
    /// Promiser agent offering `+b`.
    pub promiser: A,
    /// Consumer agent accepting `-b`.
    pub consumer: A,
    /// Non-empty mutual-information overlap `b₁ ∩ b₂`.
    pub overlap: M,
}

/// Error returned when a system's dependency graph contains an unstratifiable cycle
/// (any strongly connected component containing a negated condition edge or value-derivation `Obs` edge).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError<P> {
    /// The strongly connected component contains at least one strict stratum barrier
    /// (`Not` or `Spec::Derived`) and therefore admits no canonical stratified fixed point.
    UnstratifiableCycle(BTreeSet<P>),
}

impl<P: fmt::Debug> fmt::Display for EvalError<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnstratifiableCycle(scc) => {
                write!(f, "unstratifiable dependency cycle over {scc:?}")
            }
        }
    }
}

impl<P: fmt::Debug> core::error::Error for EvalError<P> {}

/// Diagnostic warning for incomplete promise information.
///
/// Flagged when a target of a conditional or derived promise lies outside the
/// witness observability scope of one of its own surface dependencies
/// (`arXiv:1505.01716v1` Def. L475, `arXiv:2606.08552v1` L671).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncompleteInfoWarning<A, P> {
    /// Conditional or derived promise with incomplete information.
    pub conditional_promise: P,
    /// Surface dependency (owned by the same promiser) whose witness scope omits `blind_target`.
    pub dependency: P,
    /// Target agent unable to observe `dependency`.
    pub blind_target: A,
}

/// Static diagnostic warning emitted by [`PromiseSystem::lint`].
///
/// Reports observations, conditions, or targets that are syntactically well-typed
/// yet structurally vacuous, blocked by an opaque chamber wall, unsatisfiable, or
/// scope-incomplete. (Polarity mismatches are impossible by construction under [`Obs::Bindings`].)
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConditionWarning<A, P> {
    /// Observation references a promise identifier not registered in the system.
    DanglingRef {
        /// Promise containing the reference.
        promise: P,
        /// Missing referenced promise identifier.
        referenced: P,
    },
    /// [`Obs::Promise`] references a promise made by an agent outside `promiser`'s boundary
    /// (neither `promiser` itself nor a strict descendant).
    OutsideBoundary {
        /// Promise containing the reference.
        promise: P,
        /// Referenced promise identifier.
        referenced: P,
        /// Promiser of `promise`.
        promiser: A,
        /// Actual promiser of `referenced`.
        actual_promiser: A,
    },
    /// [`Obs::Bindings`] references a promise not directly owned by `promiser` itself
    /// (always empty by autonomy).
    NotOwnPromise {
        /// Promise containing the `Obs::Bindings` reference.
        promise: P,
        /// Referenced promise identifier.
        referenced: P,
        /// Expected owner (`promiser` of `promise`).
        expected: A,
        /// Actual promiser of `referenced`.
        actual: A,
    },
    /// [`Obs::Promise`] references a strict descendant hidden behind an intermediate opaque
    /// chamber wall (structurally blocked by recursive Law II encapsulation).
    OpaqueWallBlocked {
        /// Enclosing superagent promise attempting to look past an inner opaque chamber wall.
        promise: P,
        /// Referenced descendant promise identifier.
        referenced: P,
        /// Enclosing superagent promiser.
        superagent: A,
        /// Actual promiser hidden behind an inner opaque superagent.
        target_promiser: A,
    },
    /// [`Cond::Count`] or [`Cond::AtLeast`] requires a threshold strictly exceeding the
    /// maximum statically achievable count (permanently false).
    UnsatisfiableMinCount {
        /// Promise containing the unsatisfiable threshold.
        promise: P,
        /// Minimum count `k` required.
        required: usize,
        /// Maximum statically achievable count (`max_obs_sum` or `cs.len()`).
        max_possible: usize,
    },
    /// Explicit `AgentSet::Set` target names an agent not registered anywhere in the system.
    UnknownTargetAgent {
        /// Promise carrying the unregistered target agent.
        promise: P,
        /// Unregistered target agent identifier.
        target: A,
    },
    /// Incomplete promise information: a target cannot witness a surface dependency.
    IncompleteInformation(IncompleteInfoWarning<A, P>),
}

/// Result of resolving a [`PromiseSystem`] under an observer-local assessment `α(a, π)`.
pub struct Resolved<A, P, D: BodyAlgebra> {
    /// Effective resolved body of every quenched promise (`State : P -> Option<Body<O, U>>`).
    pub bodies: BTreeMap<P, Body<D::Offer, D::Use>>,
    /// Active bindings between quenched offers and quenched uses assessed kept by consumers.
    pub bindings: Vec<Binding<A, P, D::Overlap>>,
    /// Assigned stratification rank per promise.
    pub strata: BTreeMap<P, usize>,
}

impl<A, P, D> Clone for Resolved<A, P, D>
where
    A: Clone,
    P: Clone,
    D: BodyAlgebra,
    D::Offer: Clone,
    D::Use: Clone,
    D::Overlap: Clone,
{
    fn clone(&self) -> Self {
        Self {
            bodies: self.bodies.clone(),
            bindings: self.bindings.clone(),
            strata: self.strata.clone(),
        }
    }
}

impl<A, P, D> fmt::Debug for Resolved<A, P, D>
where
    A: fmt::Debug,
    P: fmt::Debug,
    D: BodyAlgebra,
    D::Offer: fmt::Debug,
    D::Use: fmt::Debug,
    D::Overlap: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Resolved")
            .field("bodies", &self.bodies)
            .field("bindings", &self.bindings)
            .field("strata", &self.strata)
            .finish()
    }
}

impl<A, P, D> PartialEq for Resolved<A, P, D>
where
    A: PartialEq,
    P: PartialEq,
    D: BodyAlgebra,
    D::Offer: PartialEq,
    D::Use: PartialEq,
    D::Overlap: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.bodies == other.bodies
            && self.bindings == other.bindings
            && self.strata == other.strata
    }
}

impl<A, P, D> Eq for Resolved<A, P, D>
where
    A: Eq,
    P: Eq,
    D: BodyAlgebra,
    D::Offer: Eq,
    D::Use: Eq,
    D::Overlap: Eq,
{
}

impl<A, P: Ord, D: BodyAlgebra> Resolved<A, P, D> {
    /// Returns `true` if promise `id` quenched (is active with a resolved body).
    #[must_use]
    pub fn is_quenched<Q: ?Sized + Ord>(&self, id: &Q) -> bool
    where
        P: Borrow<Q>,
    {
        self.bodies.contains_key(id)
    }

    /// Returns the resolved [`Body`] of promise `id` if quenched.
    #[must_use]
    pub fn body<Q: ?Sized + Ord>(&self, id: &Q) -> Option<&Body<D::Offer, D::Use>>
    where
        P: Borrow<Q>,
    {
        self.bodies.get(id)
    }

    /// Returns the resolved offer payload of promise `id` if it quenched as an `Offer`.
    #[must_use]
    pub fn offer<Q: ?Sized + Ord>(&self, id: &Q) -> Option<&D::Offer>
    where
        P: Borrow<Q>,
    {
        match self.bodies.get(id) {
            Some(Body::Offer(o)) => Some(o),
            _ => None,
        }
    }

    /// Returns the resolved acceptance/use payload of promise `id` if it quenched as a `Use`.
    #[must_use]
    pub fn use_body<Q: ?Sized + Ord>(&self, id: &Q) -> Option<&D::Use>
    where
        P: Borrow<Q>,
    {
        match self.bodies.get(id) {
            Some(Body::Use(u)) => Some(u),
            _ => None,
        }
    }
}

/// Shorthand for the promise registry map stored inside [`PromiseSystem`].
pub type PromiseMap<A, P, D, R = Infallible> = BTreeMap<P, AlgebraPromise<A, P, D, R>>;
