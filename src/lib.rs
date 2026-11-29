//! # Baugr
//!
//! A minimal, `#![no_std]` (`alloc`), zero-dependency, formally verified Rust
//! library for **Promise Theory** and **Semantic Spacetime γ(3,4)**, derived
//! directly from Jan Bergstra and Mark Burgess (`arXiv:0810.3294v5`, `1401.3381v1`,
//! `1411.5563`, `1505.01716v1`, `2506.07756v2`, `2606.08552v1`) and machine-checked
//! in Lean 4 (`lean/Baugr/Thm/`).
//!
//! ## Quick Start (Conditional Promise Law `+b | -c`)
//! ```
//! use baugr::{Polarity, Promise, PromiseGraph};
//!
//! #[derive(Clone, Debug, PartialEq, Eq)]
//! struct AcPower { voltage: u16, watts: u32 }
//! #[derive(Clone, Debug, PartialEq, Eq)]
//! struct MainsSense;
//!
//! let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();
//! g.add_agent("load");
//! // 1. Grid offers `+AcPower` to battery and load.
//! let mains = g.add_promise(Promise::fixed(
//!     "grid",
//!     Polarity::Plus,
//!     ["battery", "load"],
//!     AcPower { voltage: 230, watts: 5000 },
//! ));
//! // 2. Conditional Promise Law: battery explicitly declares `-MainsSense` targeting `grid`
//! //    (bilateral `+` / `-` binding enforced by the kernel; `load` is added to `scope` for Complete Information).
//! let sense = g.add_promise(
//!     Promise::new(
//!         "battery",
//!         Polarity::Minus,
//!         ["grid"],
//!         |other| *other.promiser() == "grid" && other.body_is::<AcPower>(),
//!         |obs| obs.of::<AcPower>().any(|(_, o)| o.assessment).then_some(MainsSense),
//!     )
//!     .also_visible_to(["load"]),
//! );
//! // 3. Battery offers `+AcPower` backup to `load`, conditioned on its OWN `-MainsSense`.
//! let backup = g.add_promise(Promise::new(
//!     "battery",
//!     Polarity::Plus,
//!     ["load"],
//!     move |other| other.is(sense),
//!     move |obs| {
//!         let mains_live = obs.get(sense).is_some_and(|(_, o)| o.assessment);
//!         (!mains_live).then_some(AcPower { voltage: 230, watts: 1500 })
//!     },
//! ));
//!
//! assert!(g.lint().is_empty());
//! // Mains healthy -> backup stays inactive.
//! assert!(!g.resolve_optimistic().unwrap().is_active(backup));
//!
//! // Mains broken at battery -> `-MainsSense` drops -> `+backup` activates with 1500 W!
//! let outage = g.resolve(|obs, p| !(*obs == "battery" && p.is(mains))).unwrap();
//! assert_eq!(outage.get(backup), Some(&AcPower { voltage: 230, watts: 1500 }));
//! ```
//!
//! ## Modules
//! - [`promise`]: Concrete [`Promise<A, B, V>`] type, [`Polarity`] (`+`/`-`), plain
//!   `BTreeSet` `target` (who can bind/act) & `scope` (who can observe/assess), typed
//!   [`PromiseHandle<B>`], generic subjective assessments `α(observer, promise) -> V`,
//!   the Bilateral Promise Law (`can_depend`), opaque containment chambers, and
//!   single-pass acyclic resolution over [`PromiseGraph<A, V>`].
//! - [`spacetime`]: Strict typed Semantic Spacetime γ(3,4) with 3 node meta-types
//!   (`Event`, `Thing`, `Concept`), 4 signed link meta-types (`Near`, `±LeadsTo`,
//!   `±Contains`, `±Expresses`), dual-link normalized light cones, and quotient `coarse_grain`.
//! - [`projection`]: Canonical well-formed functor `Φ : PromiseGraph -> γ(3,4)` and
//!   superagent coarse-graining directories.

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

mod cache;
pub mod projection;
pub mod promise;
pub mod spacetime;

pub use projection::{CoarseGrainingDirectory, SstNode, directory_of, project_sst};
pub use promise::{
    ContainmentError, CycleError, Diagnostic, Observations, Observed, Polarity, Promise,
    PromiseGraph, PromiseHandle, PromiseId, PromiseRef, Resolved,
};
pub use spacetime::{CoarseGrainError, LinkKind, NodeKind, SstEdge, SstError, SstGraph};
