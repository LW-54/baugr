//! Minimal tailored Rust Promise Theory adapter for `coffee`.
//!
//! Deliberately small, transparent, and domain-neutral:
//!   - Strictly 3 canonical directionals (`Offer`, `Accept`, `Impose`).
//!   - `ScopedMedium` delivers strictly `fragments_for(observer)` (scope-local perception)
//!     and optionally logs a black-box `Trace` (`emit` / `withdraw` / `observe` / `act`).
//!   - Zero central orchestrator, zero hidden callbacks, zero `react` naming.

/// The three canonical Bergstra–Burgess directionals (`+`, `-`, `!`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirKind {
    Offer,
    Accept,
    Impose,
}

impl DirKind {
    /// Lean 4 constructor spelling for `Baugr.DirKind`.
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
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceAction<A, B, C> {
    Emit(Directional<A, B, C>),
    Withdraw(Directional<A, B, C>),
    Observe(Directional<A, B, C>),
    Act,
}

/// Timestamped black-box runtime trace event (`Baugr.TraceEvent`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEvent<A, B, C> {
    pub step: u64,
    pub actor: A,
    pub action: TraceAction<A, B, C>,
}

/// Non-coercive scoped directional medium.
///
/// Agents publish/withdraw directionals into this medium and can ONLY read fragments
/// whose `scope` contains their own identity (`fragments_for`). Optionally records a
/// black-box observational trace for independent post-run Lean 4 verification.
#[derive(Debug, Clone)]
pub struct ScopedMedium<A, B, C> {
    active: Vec<Directional<A, B, C>>,
    observed_cache: Vec<(A, Directional<A, B, C>)>,
    trace: Vec<TraceEvent<A, B, C>>,
    step_counter: u64,
    record_trace: bool,
}

impl<A: Clone + PartialEq, B: Clone + PartialEq, C: Clone + PartialEq> ScopedMedium<A, B, C> {
    #[must_use]
    pub const fn new(record_trace: bool) -> Self {
        Self {
            active: Vec::new(),
            observed_cache: Vec::new(),
            trace: Vec::new(),
            step_counter: 0,
            record_trace,
        }
    }

    fn next_step(&mut self) -> u64 {
        self.step_counter = self.step_counter.saturating_add(1);
        self.step_counter
    }

    /// Publishes a directional into the active medium on behalf of `actor`.
    pub fn emit(&mut self, actor: A, d: Directional<A, B, C>) {
        if self.record_trace {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor,
                action: TraceAction::Emit(d.clone()),
            });
        }
        self.active.push(d);
    }

    /// Withdraws all active copies of `d` from the medium on behalf of `actor`.
    pub fn withdraw(&mut self, actor: A, d: &Directional<A, B, C>) {
        let existed = self.active.iter().any(|x| x == d);
        if !existed {
            return;
        }
        self.active.retain(|x| x != d);
        self.observed_cache.retain(|(_, cached)| cached != d);
        if self.record_trace {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor,
                action: TraceAction::Withdraw(d.clone()),
            });
        }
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
            self.withdraw(actor.clone(), &d);
        }
    }

    /// Scope-local perception (`fragmentsFor obs active`): returns ONLY active directionals
    /// whose `scope` contains `observer`, recording `Observe` events for newly observed
    /// active fragments (avoiding redundant poll noise on unchanged ticks).
    pub fn observe_fragments(&mut self, observer: &A) -> Vec<Directional<A, B, C>> {
        let visible: Vec<Directional<A, B, C>> = self
            .active
            .iter()
            .filter(|d| d.scope.contains(observer))
            .cloned()
            .collect();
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

    /// Records an opaque internal/external action (`TraceAction.act`) without disclosing internals.
    pub fn record_act(&mut self, actor: A) {
        if self.record_trace {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor,
                action: TraceAction::Act,
            });
        }
    }

    /// Returns the full recorded black-box trace.
    #[must_use]
    pub fn trace(&self) -> &[TraceEvent<A, B, C>] {
        &self.trace
    }
}

/// Trait for formatting domain types directly into idiomatic Lean 4 expressions.
pub trait ToLeanExpr {
    fn to_lean_expr(&self) -> String;
}

/// Formats a `Directional` as an idiomatic Lean 4 `Baugr.Directional` record literal.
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
