//! Compact Compressed Sparse Row (CSR) adjacency list over dense integer indices.

use alloc::vec;
use alloc::vec::Vec;

use super::search::to_usize;

/// Compact Compressed Sparse Row (CSR) adjacency list over dense `u32` IDs.
#[derive(Clone)]
pub(in crate::backend) struct Csr {
    offsets: Vec<usize>,
    data: Vec<u32>,
}

impl Csr {
    pub(in crate::backend) const fn empty() -> Self {
        Self {
            offsets: Vec::new(),
            data: Vec::new(),
        }
    }

    pub(in crate::backend) const fn from_raw(offsets: Vec<usize>, data: Vec<u32>) -> Self {
        Self { offsets, data }
    }

    #[inline]
    pub(in crate::backend) const fn is_empty_offsets(&self) -> bool {
        self.offsets.is_empty()
    }

    #[inline]
    pub(in crate::backend) const fn data_len(&self) -> usize {
        self.data.len()
    }

    #[inline]
    pub(in crate::backend) fn offsets(&self) -> &[usize] {
        &self.offsets
    }

    #[inline]
    pub(in crate::backend) fn data(&self) -> &[u32] {
        &self.data
    }

    /// Builds a CSR from a slice of `(bucket_idx, item)` pairs via two-pass counting scatter.
    pub(in crate::backend) fn from_pairs(num_buckets: usize, pairs: &[(u32, u32)]) -> Self {
        if num_buckets == 0 || pairs.is_empty() {
            return Self::empty();
        }
        let mut offsets = vec![0usize; num_buckets.saturating_add(1)];
        for &(b, _) in pairs {
            if let Some(slot) = offsets.get_mut(to_usize(b).saturating_add(1)) {
                *slot = slot.saturating_add(1);
            }
        }
        let mut running = 0usize;
        for slot in &mut offsets {
            running = running.saturating_add(*slot);
            *slot = running;
        }
        let mut data = vec![0u32; pairs.len()];
        for &(b, item) in pairs {
            let b_i = to_usize(b);
            if b_i < num_buckets
                && let Some(pos) = offsets.get_mut(b_i)
            {
                if let Some(dst) = data.get_mut(*pos) {
                    *dst = item;
                }
                *pos = pos.saturating_add(1);
            }
        }
        offsets.rotate_right(1);
        if let Some(first) = offsets.first_mut() {
            *first = 0;
        }
        Self { offsets, data }
    }

    #[inline]
    pub(in crate::backend) fn slice(&self, bucket: u32) -> &[u32] {
        let i = to_usize(bucket);
        let (Some(&start), Some(&end)) =
            (self.offsets.get(i), self.offsets.get(i.saturating_add(1)))
        else {
            return &[];
        };
        self.data.get(start..end).unwrap_or(&[])
    }

    /// Streams every bucket's slice sequentially without per-step offset indexing.
    #[inline]
    pub(in crate::backend) fn iter_slices(&self) -> impl Iterator<Item = &[u32]> {
        self.offsets.windows(2).map(|w| match w {
            &[start, end] => self.data.get(start..end).unwrap_or(&[]),
            _ => &[],
        })
    }
}
