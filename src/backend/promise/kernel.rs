//! Type-erased promise storage and single-allocation computed kernel (`ComputedKernel`).

use alloc::collections::BTreeSet;
use alloc::sync::Arc;
use core::any::{Any, TypeId};
use core::fmt;
use core::marker::PhantomData;

use super::engine::columns::{MakeColumnPairFn, make_column_pair_for};
use crate::promise::{Observations, Observed, Polarity, PromiseHandle, PromiseId, PromiseRef};

/// Single-allocation type-erased kernel unifying observation filter, evaluation,
/// closure batching identity, and typed column factory in one `Arc`.
pub(super) trait ComputedKernel<A, V>: Send + Sync {
    fn observes(&self, other: PromiseRef<'_, A>) -> bool;
    fn eval_into(&self, obs: &[Observed<'_, A, V>], staging: &mut dyn Any) -> bool;
    fn kernel_type_id(&self) -> TypeId;
    fn make_pair_fn(&self) -> MakeColumnPairFn;
}

struct KernelImpl<B, O, E> {
    observes: O,
    eval: E,
    _body: PhantomData<fn() -> B>,
}

impl<A, B, V, O, E> ComputedKernel<A, V> for KernelImpl<B, O, E>
where
    B: Send + Sync + 'static,
    O: Fn(PromiseRef<'_, A>) -> bool + Send + Sync + 'static,
    E: Fn(Observations<'_, A, V>) -> Option<B> + Send + Sync + 'static,
{
    #[inline]
    fn observes(&self, other: PromiseRef<'_, A>) -> bool {
        (self.observes)(other)
    }

    #[inline]
    fn eval_into(&self, obs: &[Observed<'_, A, V>], staging: &mut dyn Any) -> bool {
        staging.downcast_mut::<Option<B>>().is_some_and(|slot| {
            let val = (self.eval)(Observations::from_slice(obs));
            let active = val.is_some();
            *slot = val;
            active
        })
    }

    #[inline]
    fn kernel_type_id(&self) -> TypeId {
        TypeId::of::<Self>()
    }

    #[inline]
    fn make_pair_fn(&self) -> MakeColumnPairFn {
        make_column_pair_for::<B>
    }
}

pub(super) enum Behavior<A, V> {
    Fixed(Arc<dyn Any + Send + Sync>),
    Computed(Arc<dyn ComputedKernel<A, V>>),
}

impl<A, V> Clone for Behavior<A, V> {
    fn clone(&self) -> Self {
        match self {
            Self::Fixed(val) => Self::Fixed(Arc::clone(val)),
            Self::Computed(kernel) => Self::Computed(Arc::clone(kernel)),
        }
    }
}

pub(super) struct ErasedPromise<A, V> {
    pub(super) id: PromiseId,
    pub(super) promiser: A,
    pub(super) polarity: Polarity,
    pub(super) target: BTreeSet<A>,
    /// `None` means visibility `scope` equals `target` (the default); `Some(s)` is an explicit override.
    pub(super) scope: Option<BTreeSet<A>>,
    pub(super) body_type_id: TypeId,
    pub(super) behavior: Behavior<A, V>,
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
    pub(super) const fn effective_scope(&self) -> &BTreeSet<A> {
        match &self.scope {
            Some(s) => s,
            None => &self.target,
        }
    }

    #[inline]
    pub(super) const fn as_ref(&self) -> PromiseRef<'_, A> {
        PromiseRef::from_parts(
            self.id,
            &self.promiser,
            self.polarity,
            &self.target,
            self.effective_scope(),
            self.body_type_id,
        )
    }
}

/// Internal backing of [`crate::promise::Promise<A, B, V>`].
pub struct PromiseCore<A, B, V> {
    pub(super) inner: ErasedPromise<A, V>,
    _body: PhantomData<fn() -> B>,
}

impl<A: Clone, B, V> Clone for PromiseCore<A, B, V> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
            _body: PhantomData,
        }
    }
}

impl<A: fmt::Debug, B, V> fmt::Debug for PromiseCore<A, B, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.inner.fmt(f)
    }
}

impl<A, B: Send + Sync + 'static, V> PromiseCore<A, B, V> {
    #[must_use]
    pub(crate) fn fixed<I>(promiser: A, polarity: Polarity, target: I, body: B) -> Self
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

    #[must_use]
    pub(crate) fn new<I, O, E>(
        promiser: A,
        polarity: Polarity,
        target: I,
        observes: O,
        eval: E,
    ) -> Self
    where
        A: Ord + Clone,
        I: IntoIterator<Item = A>,
        O: Fn(PromiseRef<'_, A>) -> bool + Send + Sync + 'static,
        E: Fn(Observations<'_, A, V>) -> Option<B> + Send + Sync + 'static,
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
                behavior: Behavior::Computed(Arc::new(KernelImpl {
                    observes,
                    eval,
                    _body: PhantomData::<fn() -> B>,
                })),
            },
            _body: PhantomData,
        }
    }

    #[must_use]
    pub(crate) fn with_scope(mut self, scope: impl IntoIterator<Item = A>) -> Self
    where
        A: Ord,
    {
        self.inner.scope = Some(scope.into_iter().collect());
        self
    }

    #[must_use]
    pub(crate) fn also_visible_to(mut self, observers: impl IntoIterator<Item = A>) -> Self
    where
        A: Ord + Clone,
    {
        for observer in observers {
            if let Some(scope) = &mut self.inner.scope {
                scope.insert(observer);
            } else if !self.inner.target.contains(&observer) {
                let mut scope = self.inner.target.clone();
                scope.insert(observer);
                self.inner.scope = Some(scope);
            }
        }
        self
    }

    #[must_use]
    pub(crate) const fn id(&self) -> PromiseId {
        self.inner.id
    }

    #[must_use]
    pub(crate) const fn handle(&self) -> PromiseHandle<B> {
        PromiseHandle::from_id(self.inner.id)
    }

    #[must_use]
    pub(crate) const fn promiser(&self) -> &A {
        &self.inner.promiser
    }

    #[must_use]
    pub(crate) const fn polarity(&self) -> Polarity {
        self.inner.polarity
    }

    #[must_use]
    pub(crate) const fn target(&self) -> &BTreeSet<A> {
        &self.inner.target
    }

    #[must_use]
    pub(crate) const fn scope(&self) -> &BTreeSet<A> {
        self.inner.effective_scope()
    }
}
