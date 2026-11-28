//! # Baugr
//!
//! A minimal, `#![no_std]` (`alloc`), zero-dependency, formally verified Rust
//! library for **Promise Theory** and **Semantic Spacetime γ(3,4)**, derived
//! directly from Jan Bergstra and Mark Burgess (`arXiv:0810.3294v5`, `1401.3381v1`,
//! `1505.01716v1`, `2506.07756v2`, `2606.08552v1`) and machine-checked in Lean 4
//! (`lean/Baugr/Thm/`).
//!
//! ## Quick Start
//! ```
//! use std::collections::BTreeSet;
//! use baugr::{Polarity, Promise, PromiseGraph};
//!
//! #[derive(Clone, Debug, PartialEq, Eq)]
//! struct AcPower { voltage: u16, watts: u32 }
//!
//! // Each promise is constructed independently — no central PromiseKind or Body enum!
//! let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
//! let mains = g.add_promise(Promise::fixed(
//!     "grid",
//!     Polarity::Plus,
//!     BTreeSet::from(["battery", "load"]),
//!     BTreeSet::from(["battery", "load"]),
//!     AcPower { voltage: 230, watts: 5000 },
//! ));
//! let backup = g.add_promise(Promise::new(
//!     "battery",
//!     Polarity::Plus,
//!     BTreeSet::from(["load"]),
//!     BTreeSet::from(["load"]),
//!     |other| other.polarity() == Polarity::Plus && other.body_is::<AcPower>(),
//!     |obs| {
//!         let mains_live = obs.iter().any(|o| o.assessment && o.body::<AcPower>().is_some());
//!         (!mains_live).then_some(AcPower { voltage: 230, watts: 1500 })
//!     },
//! ));
//!
//! // Mains healthy -> backup stays inactive.
//! assert!(!g.resolve_optimistic().unwrap().is_active(backup));
//!
//! // Mains broken at battery -> backup activates with strongly typed `AcPower`!
//! let outage = g.resolve(|obs, p| !(*obs == "battery" && p.is(&mains))).unwrap();
//! assert_eq!(outage.get(&backup), Some(&AcPower { voltage: 230, watts: 1500 }));
//! ```
//!
//! ## Modules
//! - [`promise`]: Concrete [`Promise<A, B, V>`] type, [`Polarity`] (`+`/`-`), plain
//!   `BTreeSet` `target` & `scope`, typed [`PromiseHandle<B>`], generic subjective
//!   assessments `α(observer, promise) -> V`, opaque containment chambers, and
//!   single-pass acyclic resolution over [`PromiseGraph<A, V>`].
//! - [`spacetime`]: Strict typed Semantic Spacetime γ(3,4) with 3 node meta-types
//!   (`Event`, `Thing`, `Concept`), 4 signed link meta-types (`Near`, `±LeadsTo`,
//!   `±Contains`, `±Expresses`), dual-link normalized light cones, and quotient `coarse_grain`.
//! - [`projection`]: Canonical well-formed functor `Φ : PromiseGraph -> γ(3,4)` and
//!   superagent coarse-graining directories.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod projection;
pub mod promise;
pub mod spacetime;

pub use projection::{CoarseGrainingDirectory, SstNode, directory_of, project_sst};
pub use promise::{
    ContainmentError, CycleError, Diagnostic, Observed, Polarity, Promise, PromiseGraph,
    PromiseHandle, PromiseId, PromiseRef, Resolved,
};
pub use spacetime::{CoarseGrainError, LinkKind, NodeKind, SstEdge, SstError, SstGraph};
