//! Type-erased, zero-per-promise-allocation typed body columns (`Vec<Option<B>>`)
//! for heterogeneous open-payload promise resolution (`#![forbid(unsafe_code)]`).

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::any::{Any, TypeId};

use crate::backend::repr::search::{to_u32, to_usize};

const FIXED_COL: u32 = u32::MAX;

/// Compact 8-byte dense location of a promise's resolved body inside [`super::ResolvedCore`].
///
/// `col == u32::MAX` denotes an immutable unconditional promise stored once in `fixed[slot]`;
/// any other `col` denotes a computed promise stored in `columns[col]` at index `slot`.
#[derive(Clone, Copy)]
pub(super) struct BodyLoc {
    col: u32,
    slot: u32,
}

impl BodyLoc {
    #[inline]
    pub(super) const fn fixed(idx: u32) -> Self {
        Self {
            col: FIXED_COL,
            slot: idx,
        }
    }

    #[inline]
    pub(super) const fn column(col: u32, slot: u32) -> Self {
        Self { col, slot }
    }

    #[inline]
    pub(super) const fn as_fixed(self) -> Option<u32> {
        if self.col == FIXED_COL {
            Some(self.slot)
        } else {
            None
        }
    }

    #[inline]
    pub(super) const fn as_column(self) -> Option<(u32, u32)> {
        if self.col == FIXED_COL {
            None
        } else {
            Some((self.col, self.slot))
        }
    }
}

/// Type-erased dense column holding `Vec<Option<B>>` for all computed promises of payload type `B`.
pub(in crate::backend::promise) trait BodyColumn: Send + Sync {
    fn as_any(&self) -> &(dyn Any + Send + Sync);
    fn get_any(&self, slot: usize) -> Option<&(dyn Any + Send + Sync)>;
    fn is_some(&self, slot: usize) -> bool;
    fn commit_slot(&mut self, staging: &mut dyn Any, slot: usize);
}

impl<B: Send + Sync + 'static> BodyColumn for Vec<Option<B>> {
    #[inline]
    fn as_any(&self) -> &(dyn Any + Send + Sync) {
        self
    }

    #[inline]
    fn get_any(&self, slot: usize) -> Option<&(dyn Any + Send + Sync)> {
        let val: &(dyn Any + Send + Sync) = self.get(slot)?.as_ref()?;
        Some(val)
    }

    #[inline]
    fn is_some(&self, slot: usize) -> bool {
        self.get(slot).is_some_and(Option::is_some)
    }

    #[inline]
    fn commit_slot(&mut self, staging: &mut dyn Any, slot: usize) {
        if let Some(src) = staging.downcast_mut::<Option<B>>()
            && let Some(dst) = self.get_mut(slot)
        {
            *dst = src.take();
        }
    }
}

pub(in crate::backend::promise) type MakeColumnPairFn =
    fn(usize) -> (Box<dyn BodyColumn>, Box<dyn Any + Send + Sync>);

pub(in crate::backend::promise) fn make_column_pair_for<B: Send + Sync + 'static>(
    len: usize,
) -> (Box<dyn BodyColumn>, Box<dyn Any + Send + Sync>) {
    let mut v: Vec<Option<B>> = Vec::with_capacity(len);
    v.resize_with(len, || None);
    (Box::new(v), Box::new(Option::<B>::None))
}

/// Factory metadata for one distinct computed payload type `B`.
#[derive(Clone, Copy)]
pub(super) struct ColumnSpec {
    pub(super) type_id: TypeId,
    pub(super) len: usize,
    pub(super) make_pair: MakeColumnPairFn,
}

impl ColumnSpec {
    #[inline]
    pub(super) fn alloc_pair(self) -> (Box<dyn BodyColumn>, Box<dyn Any + Send + Sync>) {
        (self.make_pair)(self.len)
    }
}

/// Helper building dense [`BodyLoc`] assignments and distinct [`ColumnSpec`]s for a graph.
pub(super) struct ColumnPlanner {
    pub(super) fixed: Vec<Arc<dyn Any + Send + Sync>>,
    pub(super) specs: Vec<ColumnSpec>,
}

impl ColumnPlanner {
    pub(super) const fn new() -> Self {
        Self {
            fixed: Vec::new(),
            specs: Vec::new(),
        }
    }

    #[inline]
    pub(super) fn add_fixed(&mut self, body: Arc<dyn Any + Send + Sync>) -> BodyLoc {
        let idx = to_u32(self.fixed.len());
        self.fixed.push(body);
        BodyLoc::fixed(idx)
    }

    #[inline]
    pub(super) fn add_computed(&mut self, type_id: TypeId, make_pair: MakeColumnPairFn) -> BodyLoc {
        if let Some((col_i, spec)) = self
            .specs
            .iter_mut()
            .enumerate()
            .find(|(_, s)| s.type_id == type_id)
        {
            let slot = to_u32(spec.len);
            spec.len = spec.len.saturating_add(1);
            return BodyLoc::column(to_u32(col_i), slot);
        }
        let col_i = to_u32(self.specs.len());
        self.specs.push(ColumnSpec {
            type_id,
            len: 1,
            make_pair,
        });
        BodyLoc::column(col_i, 0)
    }
}

/// Looks up the active type-erased body reference for `loc` across `fixed` and `columns`.
#[inline]
pub(super) fn lookup_body<'a>(
    loc: BodyLoc,
    fixed: &'a [Arc<dyn Any + Send + Sync>],
    columns: &'a [Box<dyn BodyColumn>],
) -> Option<&'a (dyn Any + Send + Sync)> {
    if loc.col == FIXED_COL {
        fixed.get(to_usize(loc.slot)).map(|a| &**a)
    } else {
        columns
            .get(to_usize(loc.col))
            .and_then(|c| c.get_any(to_usize(loc.slot)))
    }
}

/// Checks whether `loc` currently holds an active body.
#[inline]
pub(super) fn is_loc_active(loc: BodyLoc, columns: &[Box<dyn BodyColumn>]) -> bool {
    loc.col == FIXED_COL
        || columns
            .get(to_usize(loc.col))
            .is_some_and(|c| c.is_some(to_usize(loc.slot)))
}
