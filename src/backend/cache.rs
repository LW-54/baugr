//! Transparent lazy execution-plan / index cache invalidated automatically on `&mut self`.
//!
//! Uses wait-free `std::sync::OnceLock` under the default `std` feature (preserving
//! `Send + Sync` with `#![forbid(unsafe_code)]` and zero external dependencies), and
//! escapes cleanly to a zero-size pass-through under `--no-default-features` (`#![no_std]`).

#[cfg(feature = "std")]
use alloc::sync::Arc;
#[cfg(feature = "std")]
use std::sync::OnceLock;

#[cfg(feature = "std")]
pub(in crate::backend) struct PlanCache<T> {
    cell: OnceLock<Arc<T>>,
}

#[cfg(feature = "std")]
impl<T> PlanCache<T> {
    #[inline]
    pub(in crate::backend) const fn new() -> Self {
        Self {
            cell: OnceLock::new(),
        }
    }

    #[inline]
    pub(in crate::backend) fn get(&self) -> Option<&T> {
        self.cell.get().map(Arc::as_ref)
    }

    #[inline]
    pub(in crate::backend) fn with_plan<R>(
        &self,
        init: impl FnOnce() -> T,
        f: impl FnOnce(&T) -> R,
    ) -> R {
        let plan = self.cell.get_or_init(|| Arc::new(init()));
        f(plan)
    }

    #[inline]
    pub(in crate::backend) fn clear(&mut self) {
        self.cell = OnceLock::new();
    }
}

#[cfg(feature = "std")]
impl<T> Clone for PlanCache<T> {
    #[inline]
    fn clone(&self) -> Self {
        let cell = OnceLock::new();
        if let Some(existing) = self.cell.get() {
            let _ = cell.set(Arc::clone(existing));
        }
        Self { cell }
    }
}

#[cfg(not(feature = "std"))]
pub(in crate::backend) struct PlanCache<T>(core::marker::PhantomData<fn() -> T>);

#[cfg(not(feature = "std"))]
#[allow(clippy::unused_self, clippy::needless_pass_by_ref_mut)]
impl<T> PlanCache<T> {
    #[inline]
    pub(in crate::backend) const fn new() -> Self {
        Self(core::marker::PhantomData)
    }

    #[inline]
    pub(in crate::backend) const fn get(&self) -> Option<&T> {
        None
    }

    #[inline]
    pub(in crate::backend) fn with_plan<R>(
        &self,
        init: impl FnOnce() -> T,
        f: impl FnOnce(&T) -> R,
    ) -> R {
        let plan = init();
        f(&plan)
    }

    #[inline]
    pub(in crate::backend) const fn clear(&mut self) {}
}

#[cfg(not(feature = "std"))]
impl<T> Clone for PlanCache<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self::new()
    }
}
