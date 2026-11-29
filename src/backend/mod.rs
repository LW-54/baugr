//! Private fractal implementation tree (`baugr` internals).
//!
//! Organized as nested opaque superagents enforced by Rust visibility walls:
//! - Only `promise`, `spacetime`, and `projection` expose bridges to the pure
//!   public interface facades in `src/{promise,spacetime,projection}.rs` (module
//!   `backend` itself is private to the crate).
//! - Shared low-level primitives (`cache`, `repr`, `containment`) are scoped strictly
//!   to `pub(in crate::backend)` and cannot be pierced by the public facade layer.

pub(in crate::backend) mod cache;
pub(in crate::backend) mod containment;
pub mod projection;
pub mod promise;
pub(in crate::backend) mod repr;
pub mod spacetime;
