//! Minimal Promise Theory medium for `coffee`.
//!
//! - Default production builds carry ZERO trace buffers and ZERO Lean formatting code.
//! - Enabling Cargo feature `trace` activates optional black-box trace recording + export.

/// The three canonical Bergstra–Burgess directionals (`+`, `-`, `!`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirKind {
    Offer,
    Accept,
    Impose,
}

#[cfg(feature = "trace")]
impl DirKind {
    #[must_use]
    pub const fn to_lean(self) -> &'static str {
        match self {
            Self::Offer => ".offer",
            Self::Accept => ".accept",
            Self::Impose => ".impose",
        }
    }
}

/// A single directed Promise Theory utterance (`source --(kind, body | cond)--> target / scope`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Directional<A, B, C> {
    pub source: A,
    pub kind: DirKind,
    pub body: B,
    pub cond: Option<C>,
    pub target: Vec<A>,
    pub scope: Vec<A>,
}

/// Black-box observable runtime trace action (`Baugr.TraceAction`).
#[cfg(feature = "trace")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceAction<A, B, C> {
    Emit(Directional<A, B, C>),
    Withdraw(Directional<A, B, C>),
    Observe(Directional<A, B, C>),
    Act,
}

/// Timestamped black-box runtime trace event (`Baugr.TraceEvent`).
#[cfg(feature = "trace")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEvent<A, B, C> {
    pub step: u64,
    pub actor: A,
    pub action: TraceAction<A, B, C>,
}

/// Non-coercive scoped directional medium.
///
/// Agents publish/withdraw directionals into this medium and can ONLY read fragments
/// whose `scope` contains their own identity (`observe_fragments`).
#[derive(Debug, Clone)]
pub struct ScopedMedium<A, B, C> {
    active: Vec<Directional<A, B, C>>,
    #[cfg(feature = "trace")]
    observed_cache: Vec<(A, Directional<A, B, C>)>,
    #[cfg(feature = "trace")]
    trace: Vec<TraceEvent<A, B, C>>,
    #[cfg(feature = "trace")]
    step_counter: u64,
    #[cfg(feature = "trace")]
    record_trace: bool,
}

impl<A: Clone + PartialEq, B: Clone + PartialEq, C: Clone + PartialEq> ScopedMedium<A, B, C> {
    #[must_use]
    #[cfg(not(feature = "trace"))]
    pub const fn new() -> Self {
        Self { active: Vec::new() }
    }

    #[must_use]
    #[cfg(feature = "trace")]
    pub const fn new(record_trace: bool) -> Self {
        Self {
            active: Vec::new(),
            observed_cache: Vec::new(),
            trace: Vec::new(),
            step_counter: 0,
            record_trace,
        }
    }

    #[cfg(feature = "trace")]
    fn next_step(&mut self) -> u64 {
        self.step_counter = self.step_counter.saturating_add(1);
        self.step_counter
    }

    /// Publishes a directional into the active medium on behalf of `actor`.
    pub fn emit(&mut self, actor: &A, d: Directional<A, B, C>) {
        #[cfg(feature = "trace")]
        if self.record_trace {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor: actor.clone(),
                action: TraceAction::Emit(d.clone()),
            });
        }
        #[cfg(not(feature = "trace"))]
        let _ = actor;
        self.active.push(d);
    }

    /// Withdraws all active copies of `d` from the medium on behalf of `actor`.
    pub fn withdraw(&mut self, actor: &A, d: &Directional<A, B, C>) {
        let existed = self.active.iter().any(|x| x == d);
        if !existed {
            return;
        }
        self.active.retain(|x| x != d);
        #[cfg(feature = "trace")]
        {
            self.observed_cache.retain(|(_, cached)| cached != d);
            if self.record_trace {
                let step = self.next_step();
                self.trace.push(TraceEvent {
                    step,
                    actor: actor.clone(),
                    action: TraceAction::Withdraw(d.clone()),
                });
            }
        }
        #[cfg(not(feature = "trace"))]
        let _ = actor;
    }

    /// Withdraws all active directionals emitted by `actor` matching `predicate`.
    pub fn withdraw_where<F>(&mut self, actor: &A, mut predicate: F)
    where
        F: FnMut(&Directional<A, B, C>) -> bool,
    {
        let to_remove: Vec<Directional<A, B, C>> = self
            .active
            .iter()
            .filter(|d| &d.source == actor && predicate(d))
            .cloned()
            .collect();
        for d in to_remove {
            self.withdraw(actor, &d);
        }
    }

    /// Scope-local perception (`fragmentsFor obs active`): returns ONLY active directionals
    /// whose `scope` contains `observer`.
    pub fn observe_fragments(&mut self, observer: &A) -> Vec<Directional<A, B, C>> {
        let visible: Vec<Directional<A, B, C>> = self
            .active
            .iter()
            .filter(|d| d.scope.contains(observer))
            .cloned()
            .collect();
        #[cfg(feature = "trace")]
        if self.record_trace {
            for d in &visible {
                if &d.source == observer {
                    continue;
                }
                let already_seen = self
                    .observed_cache
                    .iter()
                    .any(|(obs, cached)| obs == observer && cached == d);
                if !already_seen {
                    let step = self.next_step();
                    self.trace.push(TraceEvent {
                        step,
                        actor: observer.clone(),
                        action: TraceAction::Observe(d.clone()),
                    });
                    self.observed_cache.push((observer.clone(), d.clone()));
                }
            }
        }
        visible
    }

    /// Records an opaque internal/external action (`TraceAction.act`) when tracing is enabled.
    pub fn record_act(&mut self, actor: &A) {
        #[cfg(feature = "trace")]
        if self.record_trace {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor: actor.clone(),
                action: TraceAction::Act,
            });
        }
        #[cfg(not(feature = "trace"))]
        let _ = actor;
    }

    /// Returns the full recorded black-box trace (only compiled under `--features trace`).
    #[cfg(feature = "trace")]
    #[must_use]
    pub fn trace(&self) -> &[TraceEvent<A, B, C>] {
        &self.trace
    }
}

#[cfg(not(feature = "trace"))]
impl<A: Clone + PartialEq, B: Clone + PartialEq, C: Clone + PartialEq> Default
    for ScopedMedium<A, B, C>
{
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "trace")]
pub trait ToLeanExpr {
    fn to_lean_expr(&self) -> String;
}

#[cfg(feature = "trace")]
#[must_use]
pub fn directional_to_lean<A: ToLeanExpr, B: ToLeanExpr, C: ToLeanExpr>(
    d: &Directional<A, B, C>,
) -> String {
    let cond_str = match &d.cond {
        None => "none".to_string(),
        Some(c) => format!("some ({})", c.to_lean_expr()),
    };
    let targets = d
        .target
        .iter()
        .map(ToLeanExpr::to_lean_expr)
        .collect::<Vec<_>>()
        .join(", ");
    let scopes = d
        .scope
        .iter()
        .map(ToLeanExpr::to_lean_expr)
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{{ source := {}, kind := {}, body := {}, cond := {}, target := [{}], scope := [{}] }}",
        d.source.to_lean_expr(),
        d.kind.to_lean(),
        d.body.to_lean_expr(),
        cond_str,
        targets,
        scopes,
    )
}

/// Writes a standalone per-run Lean 4 trace proof file (compiled ONLY under `--features trace`).
///
/// # Errors
/// Returns an `io::Error` if creating parent directories or writing the trace file fails.
#[cfg(feature = "trace")]
pub fn write_trace_lean<A: ToLeanExpr, B: ToLeanExpr, C: ToLeanExpr>(
    path: &std::path::Path,
    run_name: &str,
    pkg: &str,
    types: (&str, &str, &str),
    all_agents_lean: &str,
    trace: &[TraceEvent<A, B, C>],
) -> std::io::Result<()> {
    use std::fmt::Write as _;
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)?;
    }

    let mut events_src = String::new();
    for (idx, ev) in trace.iter().enumerate() {
        let prefix = if idx == 0 { "  [ " } else { "  , " };
        let action_str = match &ev.action {
            TraceAction::Emit(d) => format!(".emit {}", directional_to_lean(d)),
            TraceAction::Withdraw(d) => format!(".withdraw {}", directional_to_lean(d)),
            TraceAction::Observe(d) => format!(".observe {}", directional_to_lean(d)),
            TraceAction::Act => ".act".to_string(),
        };
        let _ = writeln!(
            events_src,
            "{prefix}{{ step := {}, actor := {}, action := {action_str} }}",
            ev.step,
            ev.actor.to_lean_expr(),
        );
    }
    if trace.is_empty() {
        events_src.push_str("  []\n");
    } else {
        events_src.push_str("  ]\n");
    }

    let (a_ty, b_ty, c_ty) = types;
    let content = format!(
        "\
/-
  Independent Post-Run Trace Proof: `{run_name}`
  Verified standalone against cached `Baugr` + `{pkg}.Types` `.olean`s!
-/
import Baugr
import {pkg}.Types

namespace {pkg}.Traces.{run_name}

set_option maxRecDepth 8192

open Baugr {pkg}

def runTrace : Trace {a_ty} {b_ty} {c_ty} :=
{events_src}
baugr_prove_trace runTrace

theorem runTrace_within_envelope : TraceWithinEnvelope coffeeEnvelope runTrace := by
  decide

theorem runTrace_inherits_static_selfScoped : TraceSelfScoped runTrace :=
  (coffeeEnvelope_trace_capability runTrace runTrace_within_envelope).1

theorem runTrace_inherits_static_cooperativeScope : TraceCooperativeScope runTrace :=
  (coffeeEnvelope_trace_capability runTrace runTrace_within_envelope).2

def postRunSnapshot : Agent {a_ty} {b_ty} {c_ty} :=
  snapshotAgent [{all_agents_lean}] runTrace

baugr_prove postRunSnapshot

end {pkg}.Traces.{run_name}
"
    );
    std::fs::write(path, content)
}
