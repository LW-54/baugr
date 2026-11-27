//! Unified 2-atom autonomy-grounded local observations (`Obs`) and flat non-mutual
//! counting/threshold conditions (`Cond`) for Baugr v0.5.

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

/// Irreducible autonomy-grounded local observation primitive shared identically by
/// [`Cond`] and value-derived [`Spec::Derived`](super::Spec::Derived).
///
/// Every observation is structurally bounded by the observing agent's own autonomy
/// and opaque superagent chambers:
/// - [`Obs::Promise`]: intrinsic state of a promise `q` within my autonomy boundary
///   (`me` itself or a directly visible strict sub-agent), yielding cardinality `0` or `1`
///   and its resolved body.
/// - [`Obs::Bindings`]: relational visible kept opposite-polarity partner bindings of
///   my own promise `q` (kept upstream offers if `q` is `Use`, or visible kept acceptances
///   if `q` is `Offer`), yielding cardinality `0, 1, 2, …` and partner overlaps.
///   Eliminates polarity mismatches by construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Obs<P> {
    /// Intrinsic observation of promise `q` within my boundary (`me ∪ visible_interior`).
    Promise(P),
    /// Relational observation of visible kept opposite-polarity bindings of my own promise `q`.
    Bindings(P),
}

impl<P> Obs<P> {
    /// Observes a promise `q` within my boundary (`me` or a directly visible interior sub-agent).
    #[must_use]
    pub const fn promise(q: P) -> Self {
        Self::Promise(q)
    }

    /// Observes visible kept opposite-polarity bindings of my own promise `q`.
    #[must_use]
    pub const fn bindings(q: P) -> Self {
        Self::Bindings(q)
    }

    /// Returns the referenced promise identifier.
    #[must_use]
    pub const fn target_id(&self) -> &P {
        match self {
            Self::Promise(q) | Self::Bindings(q) => q,
        }
    }
}

/// Flat non-mutual condition formula on a static conditional promise (`±b | C`).
///
/// Built directly over [`Obs`] with strictly three orthogonal constructors:
/// - [`Cond::Count`]: monotone cardinality threshold `Σ_{o ∈ obs} count(o) >= k`
///   (subsumes single-promise checks, single-channel quorums, and multi-channel additive counts).
/// - [`Cond::AtLeast`]: monotone boolean threshold across sub-conditions
///   (subsumes `always`, `never`, `all`, `any`, and boolean quorums).
/// - [`Cond::Not`]: stratified negation for failover/fallback (`diesel | !bound(draw)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cond<P> {
    /// Monotone cardinality threshold across local observations: holds iff `Σ count(o) >= k`.
    Count(usize, Vec<Obs<P>>),
    /// Monotone boolean threshold across sub-conditions: holds iff at least `k` hold.
    AtLeast(usize, Vec<Self>),
    /// Stratified negation for failover/fallback semantics.
    Not(Box<Self>),
}

impl<P> Cond<P> {
    /// Unconditional tautology (`AtLeast(0, [])`).
    #[must_use]
    pub const fn always() -> Self {
        Self::AtLeast(0, Vec::new())
    }

    /// Unsatisfiable contradiction (`AtLeast(1, [])`).
    #[must_use]
    pub const fn never() -> Self {
        Self::AtLeast(1, Vec::new())
    }

    /// Holds iff local observation `obs` has cardinality at least `1`.
    #[must_use]
    pub fn has(obs: Obs<P>) -> Self {
        Self::Count(1, vec![obs])
    }

    /// Holds iff promise `q` within my boundary (`me ∪ visible_interior`) is quenched and locally kept.
    #[must_use]
    pub fn promise(q: P) -> Self {
        Self::has(Obs::Promise(q))
    }

    /// Holds iff my own promise `q` is quenched, locally kept, and visibly bound to at least `1`
    /// kept opposite-polarity partner promise.
    #[must_use]
    pub fn bound(q: P) -> Self {
        Self::has(Obs::Bindings(q))
    }

    /// Holds iff my own promise `q` is quenched, locally kept, and visibly bound to at least `min`
    /// kept opposite-polarity partner promises.
    #[must_use]
    pub fn bound_at_least(q: P, min: usize) -> Self {
        Self::Count(min, vec![Obs::Bindings(q)])
    }

    /// Monotone cardinality threshold across observations: holds iff `Σ_{o ∈ obs} count(o) >= min`.
    ///
    /// Supports both flat interior quorums (`Cond::count(2, [Obs::promise("n1"), ...])`) and
    /// multi-channel additive quorums (`Cond::count(3, [Obs::bindings("u_grid"), Obs::bindings("u_solar")])`).
    #[must_use]
    pub fn count<I>(min: usize, obs: I) -> Self
    where
        I: IntoIterator<Item = Obs<P>>,
    {
        Self::Count(min, obs.into_iter().collect())
    }

    /// Logical conjunction of all sub-conditions (`AtLeast(n, cs)`).
    #[must_use]
    pub fn all<I>(cs: I) -> Self
    where
        I: IntoIterator<Item = Self>,
    {
        let items: Vec<Self> = cs.into_iter().collect();
        Self::AtLeast(items.len(), items)
    }

    /// Logical disjunction (at least one sub-condition holds: `AtLeast(1, cs)`).
    #[must_use]
    pub fn any<I>(cs: I) -> Self
    where
        I: IntoIterator<Item = Self>,
    {
        Self::AtLeast(1, cs.into_iter().collect())
    }

    /// Monotone boolean threshold: at least `k` sub-conditions hold.
    #[must_use]
    pub fn at_least<I>(k: usize, cs: I) -> Self
    where
        I: IntoIterator<Item = Self>,
    {
        Self::AtLeast(k, cs.into_iter().collect())
    }
}

impl<P> core::ops::Not for Cond<P> {
    type Output = Self;

    fn not(self) -> Self::Output {
        Self::Not(Box::new(self))
    }
}
