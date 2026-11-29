//! Shared adaptive low-level representations (`Csr`, dense index conversions,
//! and galloping sorted lookups) reused across `containment`, `promise`, and `spacetime`.

pub(in crate::backend) mod csr;
pub(in crate::backend) mod search;
