//! Dense integer conversion helpers and adaptive sorted-slice / galloping search.

use alloc::collections::BTreeSet;
use core::cmp::Ordering;

pub(in crate::backend) const NONE_U32: u32 = u32::MAX;

#[inline]
pub(in crate::backend) fn to_usize(x: u32) -> usize {
    usize::try_from(x).unwrap_or(0)
}

#[inline]
pub(in crate::backend) fn to_u32(x: usize) -> u32 {
    u32::try_from(x).unwrap_or(NONE_U32)
}

/// Adaptive membership check over a sorted `u32` slice (linear scan for `<= 8`, binary search above).
#[inline]
pub(in crate::backend) fn slice_contains_u32(slice: &[u32], needle: u32) -> bool {
    if slice.len() <= 8 {
        slice.contains(&needle)
    } else {
        slice.binary_search(&needle).is_ok()
    }
}

/// Exponential (galloping) lookup for strictly ascending keys in sorted `agents`,
/// advancing `*lo`. Hits in 1 comparison on consecutive keys and takes $O(1 + \log d)$
/// comparisons when the index gap is $d$.
#[inline]
pub(in crate::backend) fn gallop_agent<A: Ord>(
    agents: &[&A],
    lo: &mut usize,
    key: &A,
) -> Option<u32> {
    let base = *lo;
    let tail = agents.get(base..)?;
    let &first = tail.first()?;
    match first.cmp(key) {
        Ordering::Equal => {
            *lo = base.saturating_add(1);
            return Some(to_u32(base));
        }
        Ordering::Greater => return None,
        Ordering::Less => {}
    }
    let len = tail.len();
    let mut prev = 1usize;
    let mut hi = 1usize;
    while hi < len {
        match tail.get(hi).map(|&a| a.cmp(key)) {
            Some(Ordering::Equal) => {
                let found = base.saturating_add(hi);
                *lo = found.saturating_add(1);
                return Some(to_u32(found));
            }
            Some(Ordering::Greater) | None => break,
            Some(Ordering::Less) => {
                prev = hi.saturating_add(1);
                hi = hi.saturating_mul(2).saturating_add(1);
            }
        }
    }
    let end = hi.min(len);
    let sub = tail.get(prev..end)?;
    match sub.binary_search(&key) {
        Ok(rel) => {
            let found = base.saturating_add(prev).saturating_add(rel);
            *lo = found.saturating_add(1);
            Some(to_u32(found))
        }
        Err(rel) => {
            *lo = base.saturating_add(prev).saturating_add(rel);
            None
        }
    }
}

/// Interns every element of sorted `set` present in sorted `agents`, passing its dense
/// `u32` ID to `emit`. Uses direct binary search for the first element (optimal for
/// 1-element sets and distant offsets) and exponential galloping for subsequent elements.
#[inline]
pub(in crate::backend) fn for_each_interned<A: Ord, F>(
    agents: &[&A],
    set: &BTreeSet<A>,
    mut emit: F,
) where
    F: FnMut(u32),
{
    let mut iter = set.iter();
    let Some(first) = iter.next() else {
        return;
    };
    let mut lo = match agents.binary_search(&first) {
        Ok(idx) => {
            emit(to_u32(idx));
            idx.saturating_add(1)
        }
        Err(idx) => idx,
    };
    for elem in iter {
        if let Some(id) = gallop_agent(agents, &mut lo, elem) {
            emit(id);
        }
    }
}
