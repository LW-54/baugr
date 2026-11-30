//! Capability-typed Promise Theory medium (`Port<'a, Id>`).
//!
//! Makes Promise Theory axioms compile-time invariants in ordinary stable Rust:
//!   - `Port<Id>` statically stamps `source = Id::AGENT` -> impersonation (A1) cannot compile.
//!   - `offer`/`accept`/`impose` construct `scope = {Id} ∪ targets ∪ observers` ->
//!     `SelfScoped` and `CooperativeScope` hold by construction.
//!   - `observe()` returns strictly `fragments_for(Id::AGENT)` -> out-of-scope reads (A2) cannot compile.

use std::marker::PhantomData;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirKind {
    Offer,
    Accept,
    Impose,
}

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

pub trait LeanRepr {
    fn to_lean(&self) -> String;
}

pub trait AgentRole<A: Copy + Eq> {
    const ID: A;
    const LEAN_MODULE: &'static str;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Directional<A, B, C> {
    pub source: A,
    pub kind: DirKind,
    pub body: B,
    pub cond: Option<C>,
    pub target: Vec<A>,
    pub scope: Vec<A>,
}

impl<A: LeanRepr, B: LeanRepr, C: LeanRepr> Directional<A, B, C> {
    #[must_use]
    pub fn to_lean(&self) -> String {
        let cond = match &self.cond {
            None => "none".to_string(),
            Some(c) => format!("some ({})", c.to_lean()),
        };
        let target = self
            .target
            .iter()
            .map(LeanRepr::to_lean)
            .collect::<Vec<_>>()
            .join(", ");
        let scope = self
            .scope
            .iter()
            .map(LeanRepr::to_lean)
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "{{ source := {}, kind := {}, body := {}, cond := {cond}, target := [{target}], scope := [{scope}] }}",
            self.source.to_lean(),
            self.kind.to_lean(),
            self.body.to_lean(),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceAction<A, B, C> {
    Emit(Directional<A, B, C>),
    Withdraw(Directional<A, B, C>),
    Observe(Directional<A, B, C>),
    Act,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEvent<A, B, C> {
    pub step: u64,
    pub actor: A,
    pub action: TraceAction<A, B, C>,
}

/// Non-coercive scoped directional medium.
#[derive(Debug, Clone)]
pub struct Medium<A, B, C> {
    active: Vec<Directional<A, B, C>>,
    observed: Vec<(A, Directional<A, B, C>)>,
    trace: Vec<TraceEvent<A, B, C>>,
    step: u64,
    recording: bool,
}

impl<A: Copy + Eq, B: Clone + PartialEq, C: Clone + PartialEq> Medium<A, B, C> {
    #[must_use]
    pub const fn new(recording: bool) -> Self {
        Self {
            active: Vec::new(),
            observed: Vec::new(),
            trace: Vec::new(),
            step: 0,
            recording,
        }
    }

    /// Borrows a capability-scoped `Port<Role>` bound statically to `Role::ID`.
    pub const fn port<Role: AgentRole<A>>(&mut self) -> Port<'_, A, B, C, Role> {
        Port {
            medium: self,
            _role: PhantomData,
        }
    }

    #[must_use]
    pub fn trace(&self) -> &[TraceEvent<A, B, C>] {
        &self.trace
    }

    #[must_use]
    pub fn active(&self) -> &[Directional<A, B, C>] {
        &self.active
    }

    fn next_step(&mut self) -> u64 {
        self.step = self.step.saturating_add(1);
        self.step
    }

    fn emit_for(&mut self, actor: A, d: Directional<A, B, C>) {
        if self.recording {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor,
                action: TraceAction::Emit(d.clone()),
            });
        }
        self.active.push(d);
    }

    fn withdraw_for(&mut self, actor: A, d: &Directional<A, B, C>) {
        if !self.active.iter().any(|x| x == d) {
            return;
        }
        self.active.retain(|x| x != d);
        self.observed.retain(|(_, cached)| cached != d);
        if self.recording {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor,
                action: TraceAction::Withdraw(d.clone()),
            });
        }
    }

    fn observe_for(&mut self, obs: A) -> Vec<Directional<A, B, C>> {
        let visible: Vec<_> = self
            .active
            .iter()
            .filter(|d| d.scope.contains(&obs))
            .cloned()
            .collect();
        if self.recording {
            for d in &visible {
                if d.source == obs {
                    continue;
                }
                if !self.observed.iter().any(|(o, c)| *o == obs && c == d) {
                    let step = self.next_step();
                    self.trace.push(TraceEvent {
                        step,
                        actor: obs,
                        action: TraceAction::Observe(d.clone()),
                    });
                    self.observed.push((obs, d.clone()));
                }
            }
        }
        visible
    }

    fn act_for(&mut self, actor: A) {
        if self.recording {
            let step = self.next_step();
            self.trace.push(TraceEvent {
                step,
                actor,
                action: TraceAction::Act,
            });
        }
    }
}

/// Scoped capability port bound to a single autonomous agent `Role`.
pub struct Port<'a, A, B, C, Role> {
    medium: &'a mut Medium<A, B, C>,
    _role: PhantomData<Role>,
}

/// Constructs a cooperative directional (`{source} ∪ targets ∪ observers ⊆ scope`) by construction.
#[must_use]
pub fn cooperative_dir<A: Copy + Eq, B, C>(
    source: A,
    kind: DirKind,
    body: B,
    cond: Option<C>,
    targets: &[A],
    observers: &[A],
) -> Directional<A, B, C> {
    let mut scope = vec![source];
    for &t in targets {
        if !scope.contains(&t) {
            scope.push(t);
        }
    }
    for &o in observers {
        if !scope.contains(&o) {
            scope.push(o);
        }
    }
    Directional {
        source,
        kind,
        body,
        cond,
        target: targets.to_vec(),
        scope,
    }
}

impl<A: Copy + Eq, B: Clone + PartialEq, C: Clone + PartialEq, Role: AgentRole<A>>
    Port<'_, A, B, C, Role>
{
    pub fn offer(&mut self, body: B, cond: Option<C>, targets: &[A], observers: &[A]) {
        let d = cooperative_dir(Role::ID, DirKind::Offer, body, cond, targets, observers);
        self.medium.emit_for(Role::ID, d);
    }

    pub fn accept(&mut self, body: B, targets: &[A], observers: &[A]) {
        let d = cooperative_dir(Role::ID, DirKind::Accept, body, None, targets, observers);
        self.medium.emit_for(Role::ID, d);
    }

    pub fn impose(&mut self, body: B, targets: &[A], observers: &[A]) {
        let d = cooperative_dir(Role::ID, DirKind::Impose, body, None, targets, observers);
        self.medium.emit_for(Role::ID, d);
    }

    pub fn withdraw_where<F: FnMut(&Directional<A, B, C>) -> bool>(&mut self, mut pred: F) {
        let doomed: Vec<_> = self
            .medium
            .active
            .iter()
            .filter(|d| d.source == Role::ID && pred(d))
            .cloned()
            .collect();
        for d in doomed {
            self.medium.withdraw_for(Role::ID, &d);
        }
    }

    pub fn observe(&mut self) -> Vec<Directional<A, B, C>> {
        self.medium.observe_for(Role::ID)
    }

    pub fn act(&mut self) {
        self.medium.act_for(Role::ID);
    }
}
