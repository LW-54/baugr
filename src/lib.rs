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
//! #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
//! enum PowerPromise {
//!     Mains { target: BTreeSet<&'static str>, scope: BTreeSet<&'static str>, watts: u32 },
//!     Backup { target: BTreeSet<&'static str>, scope: BTreeSet<&'static str>, watts: u32 },
//! }
//!
//! impl Promise for PowerPromise {
//!     type Agent = &'static str;
//!     type Body = u32;
//!     type Assessment = bool;
//!
//!     fn promiser(&self) -> &&'static str {
//!         match self { Self::Mains { .. } => &"grid", Self::Backup { .. } => &"battery" }
//!     }
//!     fn polarity(&self) -> Polarity { Polarity::Plus }
//!     fn target(&self) -> &BTreeSet<&'static str> {
//!         match self { Self::Mains { target, .. } | Self::Backup { target, .. } => target }
//!     }
//!     fn scope(&self) -> &BTreeSet<&'static str> {
//!         match self { Self::Mains { scope, .. } | Self::Backup { scope, .. } => scope }
//!     }
//!     fn observes(&self, other: &Self) -> bool {
//!         matches!(self, Self::Backup { .. }) && matches!(other, Self::Mains { .. })
//!     }
//!     fn eval(&self, obs: &[(&Self, Option<&u32>, bool)]) -> Option<u32> {
//!         match self {
//!             Self::Mains { watts, .. } => Some(*watts),
//!             Self::Backup { watts, .. } => {
//!                 let mains_live = obs.iter().any(|(_, b, ok)| b.is_some() && *ok);
//!                 (!mains_live).then_some(*watts)
//!             }
//!         }
//!     }
//! }
//!
//! let mut g = PromiseGraph::new();
//! let mains = PowerPromise::Mains {
//!     target: BTreeSet::from(["battery", "load"]),
//!     scope: BTreeSet::from(["battery", "load"]),
//!     watts: 5000,
//! };
//! let backup = PowerPromise::Backup {
//!     target: BTreeSet::from(["load"]),
//!     scope: BTreeSet::from(["load"]),
//!     watts: 1500,
//! };
//! g.add_promise(mains.clone());
//! g.add_promise(backup.clone());
//!
//! // Mains healthy -> backup stays inactive.
//! assert!(!g.resolve_optimistic().unwrap().is_active(&backup));
//!
//! // Mains broken at battery -> backup activates with 1500 W.
//! let outage = g.resolve(|obs, p| !(*obs == "battery" && *p == mains)).unwrap();
//! assert_eq!(outage.get(&backup), Some(&1500));
//! ```
//!
//! ## Modules
//! - [`promise`]: Core [`Promise`] trait, [`Polarity`] (`+`/`-`), plain `BTreeSet`
//!   target & visibility scopes, generic subjective assessments `α(observer, promise) -> V`,
//!   opaque containment chambers, and single-pass acyclic resolution over [`PromiseGraph`].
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
    ContainmentError, CycleError, Diagnostic, Polarity, Promise, PromiseGraph, Resolved,
};
pub use spacetime::{CoarseGrainError, LinkKind, NodeKind, SstEdge, SstError, SstGraph};
