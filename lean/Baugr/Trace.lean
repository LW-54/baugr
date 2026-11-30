/-
  Baugr.Trace — Dynamic Black-Box Observational Traces & Two-Stage Static→Runtime Proofs

  Clean separation between static declarations and runtime execution traces:
    - Production agents do not carry verification machinery; they simply emit raw events
      (in any user-chosen representation) when traced.
    - A trace records strictly black-box observable utterances (`emit`, `withdraw`, `observe`)
      plus opaque internal actions (`act`), preserving complete agent opacity.
    - Two-Stage Conditional Theorems bridge static envelopes to runtime traces:
        if every runtime `emit` lies inside a static envelope satisfying `P`
        (e.g. `SelfScoped`, `CooperativeScope`, `PromiseOnly`), then `P` holds across
        the entire run!
    - `snapshotAgent` projects the active directionals of any trace back into an `Agent A B C`,
      allowing every static theorem (`HasBinding`, `AllQuenched`, `WithinValency`, `coarseGrain`)
      to be evaluated on any dynamic runtime state.
-/
import Baugr.Core
import Baugr.Compose

namespace Baugr

/-- Observable runtime actions in a black-box Promise Theory trace.
    Agent internals remain completely opaque (`act`). -/
inductive TraceAction (A B C : Type) where
  | emit     (d : Directional A B C)
  | withdraw (d : Directional A B C)
  | observe  (d : Directional A B C)
  | act
  deriving DecidableEq, Repr

namespace TraceAction

def mapId {A₁ A₂ B C : Type} (f : A₁ → A₂) : TraceAction A₁ B C → TraceAction A₂ B C
  | .emit d     => .emit (d.mapId f)
  | .withdraw d => .withdraw (d.mapId f)
  | .observe d  => .observe (d.mapId f)
  | .act        => .act

theorem mapId_id {A B C : Type} (a : TraceAction A B C) :
    a.mapId id = a := by
  cases a <;> simp [mapId, Directional.mapId_id]

theorem mapId_comp {A₁ A₂ A₃ B C : Type} (g : A₂ → A₃) (f : A₁ → A₂) (a : TraceAction A₁ B C) :
    (a.mapId f).mapId g = a.mapId (g ∘ f) := by
  cases a <;> simp [mapId, Directional.mapId_comp]

end TraceAction

/-- A timestamped black-box trace event performed by `actor`. -/
structure TraceEvent (A B C : Type) where
  step   : Nat
  actor  : A
  action : TraceAction A B C
  deriving DecidableEq, Repr

namespace TraceEvent

def mapId {A₁ A₂ B C : Type} (f : A₁ → A₂) (ev : TraceEvent A₁ B C) : TraceEvent A₂ B C :=
  { step   := ev.step
    actor  := f ev.actor
    action := ev.action.mapId f }

theorem mapId_id {A B C : Type} (ev : TraceEvent A B C) :
    ev.mapId id = ev := by
  cases ev; simp [mapId, TraceAction.mapId_id]

theorem mapId_comp {A₁ A₂ A₃ B C : Type} (g : A₂ → A₃) (f : A₁ → A₂) (ev : TraceEvent A₁ B C) :
    (ev.mapId f).mapId g = ev.mapId (g ∘ f) := by
  cases ev; simp [mapId, TraceAction.mapId_comp]

/-- An actor may only emit or withdraw its OWN directionals (runtime Axiom of Autonomy). -/
def nonImpersonating {A B C : Type} (ev : TraceEvent A B C) : Prop :=
  match ev.action with
  | .emit d     => d.source = ev.actor
  | .withdraw d => d.source = ev.actor
  | .observe _  => True
  | .act        => True

/-- Every dynamically emitted directional includes its originator in its scope (`source ∈ σ`). -/
def selfScoped {A B C : Type} (ev : TraceEvent A B C) : Prop :=
  match ev.action with
  | .emit d => d.SelfScoped
  | _       => True

/-- Every dynamically emitted directional satisfies cooperative scope (`T ∪ {source} ⊆ σ`). -/
def cooperativeScope {A B C : Type} (ev : TraceEvent A B C) : Prop :=
  match ev.action with
  | .emit d => d.CooperativeScope
  | _       => True

/-- Every dynamically observed directional fragment includes the observing actor in its scope. -/
def scopeLocal {A B C : Type} (ev : TraceEvent A B C) : Prop :=
  match ev.action with
  | .observe d => ev.actor ∈ d.scope
  | _          => True

/-- Every dynamically emitted directional is a voluntary promise (`+` or `-`), never `!`. -/
def promiseOnly {A B C : Type} (ev : TraceEvent A B C) : Prop :=
  match ev.action with
  | .emit d => d.isPromise
  | _       => True

/-- Every dynamically emitted directional satisfies static envelope predicate `env`. -/
def withinEnvelope {A B C : Type} (env : Directional A B C → Prop) (ev : TraceEvent A B C) : Prop :=
  match ev.action with
  | .emit d => env d
  | _       => True

instance {A B C : Type} [DecidableEq A] (ev : TraceEvent A B C) : Decidable ev.nonImpersonating := by
  unfold nonImpersonating; cases ev.action <;> infer_instance

instance {A B C : Type} [DecidableEq A] (ev : TraceEvent A B C) : Decidable ev.selfScoped := by
  unfold selfScoped; cases ev.action <;> infer_instance

instance {A B C : Type} [DecidableEq A] (ev : TraceEvent A B C) : Decidable ev.cooperativeScope := by
  unfold cooperativeScope; cases ev.action <;> infer_instance

instance {A B C : Type} [DecidableEq A] (ev : TraceEvent A B C) : Decidable ev.scopeLocal := by
  unfold scopeLocal; cases ev.action <;> infer_instance

instance {A B C : Type} (ev : TraceEvent A B C) : Decidable ev.promiseOnly := by
  unfold promiseOnly; cases ev.action <;> infer_instance

instance {A B C : Type} (env : Directional A B C → Prop) [∀ d, Decidable (env d)]
    (ev : TraceEvent A B C) : Decidable (ev.withinEnvelope env) := by
  unfold withinEnvelope; cases ev.action <;> infer_instance

end TraceEvent

/-- A finite black-box observational trace of a system execution. -/
abbrev Trace (A B C : Type) := List (TraceEvent A B C)

/-- Deterministic identifier embedding on an entire trace. -/
def Trace.mapId {A₁ A₂ B C : Type} (f : A₁ → A₂) (tr : Trace A₁ B C) : Trace A₂ B C :=
  tr.map (TraceEvent.mapId f)

-- ============================================================================
-- Granular Trace Properties (each independently decidable & compositional!)
-- ============================================================================

def TraceNonImpersonating {A B C : Type} (tr : Trace A B C) : Prop :=
  ∀ ev ∈ tr, ev.nonImpersonating

def TraceSelfScoped {A B C : Type} (tr : Trace A B C) : Prop :=
  ∀ ev ∈ tr, ev.selfScoped

def TraceCooperativeScope {A B C : Type} (tr : Trace A B C) : Prop :=
  ∀ ev ∈ tr, ev.cooperativeScope

def TraceScopeLocal {A B C : Type} (tr : Trace A B C) : Prop :=
  ∀ ev ∈ tr, ev.scopeLocal

def TracePromiseOnly {A B C : Type} (tr : Trace A B C) : Prop :=
  ∀ ev ∈ tr, ev.promiseOnly

def TraceWithinEnvelope {A B C : Type} (env : Directional A B C → Prop) (tr : Trace A B C) : Prop :=
  ∀ ev ∈ tr, ev.withinEnvelope env

/-- Monotonically non-decreasing logical timestamps across a trace. -/
def TraceOrdered {A B C : Type} : Trace A B C → Prop
  | []              => True
  | [_]             => True
  | e₁ :: e₂ :: rest => e₁.step ≤ e₂.step ∧ TraceOrdered (e₂ :: rest)

instance {A B C : Type} [DecidableEq A] (tr : Trace A B C) : Decidable (TraceNonImpersonating tr) :=
  inferInstanceAs (Decidable (∀ ev ∈ tr, ev.nonImpersonating))

instance {A B C : Type} [DecidableEq A] (tr : Trace A B C) : Decidable (TraceSelfScoped tr) :=
  inferInstanceAs (Decidable (∀ ev ∈ tr, ev.selfScoped))

instance {A B C : Type} [DecidableEq A] (tr : Trace A B C) : Decidable (TraceCooperativeScope tr) :=
  inferInstanceAs (Decidable (∀ ev ∈ tr, ev.cooperativeScope))

instance {A B C : Type} [DecidableEq A] (tr : Trace A B C) : Decidable (TraceScopeLocal tr) :=
  inferInstanceAs (Decidable (∀ ev ∈ tr, ev.scopeLocal))

instance {A B C : Type} (tr : Trace A B C) : Decidable (TracePromiseOnly tr) :=
  inferInstanceAs (Decidable (∀ ev ∈ tr, ev.promiseOnly))

instance {A B C : Type} (env : Directional A B C → Prop) [∀ d, Decidable (env d)]
    (tr : Trace A B C) : Decidable (TraceWithinEnvelope env tr) :=
  inferInstanceAs (Decidable (∀ ev ∈ tr, ev.withinEnvelope env))

def decTraceOrdered {A B C : Type} : (tr : Trace A B C) → Decidable (TraceOrdered tr)
  | []              => isTrue trivial
  | [_]             => isTrue trivial
  | e₁ :: e₂ :: rest =>
    letI : Decidable (TraceOrdered (e₂ :: rest)) := decTraceOrdered (e₂ :: rest)
    inferInstanceAs (Decidable (e₁.step ≤ e₂.step ∧ TraceOrdered (e₂ :: rest)))

instance {A B C : Type} (tr : Trace A B C) : Decidable (TraceOrdered tr) :=
  decTraceOrdered tr

-- ============================================================================
-- Dynamic Active Directionals, Causal Observation & Runtime Snapshots
-- ============================================================================

/-- Updates the list of currently active directionals after a single trace event:
    - `emit d` adds `d` to active directionals;
    - `withdraw d` removes all copies of `d` from active directionals;
    - `observe` and `act` leave active directionals unchanged. -/
def activeStep {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (active : List (Directional A B C)) (ev : TraceEvent A B C) : List (Directional A B C) :=
  match ev.action with
  | .emit d     => d :: active
  | .withdraw d => active.filter (fun x => decide (x ≠ d))
  | .observe _  => active
  | .act        => active

/-- Active directionals after executing trace `tr` from initial active set `init`. -/
def activeAfter {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (init : List (Directional A B C)) (tr : Trace A B C) : List (Directional A B C) :=
  tr.foldl activeStep init

/-- Causal observation discipline from initial active set `active`:
    every `observe d` event observes a directional that is CURRENTLY active
    (previously emitted and not yet withdrawn!) AND has `ev.actor ∈ d.scope`. -/
def TraceCausalActiveAux {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (active : List (Directional A B C)) : Trace A B C → Prop
  | []         => True
  | ev :: rest =>
    (match ev.action with
     | .observe d => d ∈ active ∧ ev.actor ∈ d.scope
     | _          => True) ∧
    TraceCausalActiveAux (activeStep active ev) rest

/-- Causal observation discipline starting from an empty initial directional set. -/
def TraceCausalActive {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (tr : Trace A B C) : Prop :=
  TraceCausalActiveAux [] tr

def decTraceCausalActiveAux {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (active : List (Directional A B C)) : (tr : Trace A B C) → Decidable (TraceCausalActiveAux active tr)
  | []         => isTrue trivial
  | ev :: rest =>
    letI : Decidable (TraceCausalActiveAux (activeStep active ev) rest) :=
      decTraceCausalActiveAux (activeStep active ev) rest
    match hact : ev.action with
    | .observe d =>
      letI : Decidable (d ∈ active ∧ ev.actor ∈ d.scope) := inferInstance
      by simp only [TraceCausalActiveAux, hact]; exact inferInstance
    | .emit _     => by simp only [TraceCausalActiveAux, hact]; exact inferInstance
    | .withdraw _ => by simp only [TraceCausalActiveAux, hact]; exact inferInstance
    | .act        => by simp only [TraceCausalActiveAux, hact]; exact inferInstance

instance {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (active : List (Directional A B C)) (tr : Trace A B C) :
    Decidable (TraceCausalActiveAux active tr) :=
  decTraceCausalActiveAux active tr

instance {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (tr : Trace A B C) : Decidable (TraceCausalActive tr) :=
  inferInstanceAs (Decidable (TraceCausalActiveAux [] tr))

/-- Projects the active directionals at the end of a trace `tr` into an `Agent A B C`
    so every static Promise Theory theorem applies directly to any runtime snapshot! -/
def snapshotAgent {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (members : List A) (tr : Trace A B C) : Agent A B C :=
  { members := members
    dirs    := activeAfter [] tr }

-- ============================================================================
-- Universal Trace Theorems (Composition, Causal Soundness & Two-Stage Static→Runtime)
-- ============================================================================

theorem activeAfter_append {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (init : List (Directional A B C)) (tr₁ tr₂ : Trace A B C) :
    activeAfter init (tr₁ ++ tr₂) = activeAfter (activeAfter init tr₁) tr₂ :=
  List.foldl_append

theorem traceCausalActiveAux_append {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (init : List (Directional A B C)) (tr₁ tr₂ : Trace A B C) :
    TraceCausalActiveAux init (tr₁ ++ tr₂) ↔
      TraceCausalActiveAux init tr₁ ∧ TraceCausalActiveAux (activeAfter init tr₁) tr₂ := by
  induction tr₁ generalizing init with
  | nil => simp [TraceCausalActiveAux, activeAfter]
  | cons ev rest ih =>
    simp only [List.cons_append, TraceCausalActiveAux, activeAfter, List.foldl_cons]
    rw [ih (activeStep init ev)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Causal active observation strictly implies `TraceScopeLocal`. -/
theorem traceCausalActiveAux_implies_scopeLocal {A B C : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {active : List (Directional A B C)} {tr : Trace A B C}
    (h : TraceCausalActiveAux active tr) : TraceScopeLocal tr := by
  induction tr generalizing active with
  | nil => intro _ hmem; nomatch hmem
  | cons ev rest ih =>
    rcases h with ⟨hev, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · unfold TraceEvent.scopeLocal
      cases hact : x.action with
      | observe d => rw [hact] at hev; exact hev.2
      | emit _ => trivial
      | withdraw _ => trivial
      | act => trivial
    · exact ih hrest x hxr

theorem traceCausalActive_implies_scopeLocal {A B C : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {tr : Trace A B C} (h : TraceCausalActive tr) : TraceScopeLocal tr :=
  traceCausalActiveAux_implies_scopeLocal h

/-- Preserved trace invariants compose cleanly across trace concatenation (`tr₁ ++ tr₂`). -/
theorem traceNonImpersonating_append_iff {A B C : Type} (tr₁ tr₂ : Trace A B C) :
    TraceNonImpersonating (tr₁ ++ tr₂) ↔ TraceNonImpersonating tr₁ ∧ TraceNonImpersonating tr₂ := by
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (List.mem_append_left _ hev),
           fun ev hev => h ev (List.mem_append_right _ hev)⟩
  · rintro ⟨h1, h2⟩ ev hev
    rcases List.mem_append.mp hev with h | h
    · exact h1 ev h
    · exact h2 ev h

theorem traceSelfScoped_append_iff {A B C : Type} (tr₁ tr₂ : Trace A B C) :
    TraceSelfScoped (tr₁ ++ tr₂) ↔ TraceSelfScoped tr₁ ∧ TraceSelfScoped tr₂ := by
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (List.mem_append_left _ hev),
           fun ev hev => h ev (List.mem_append_right _ hev)⟩
  · rintro ⟨h1, h2⟩ ev hev
    rcases List.mem_append.mp hev with h | h
    · exact h1 ev h
    · exact h2 ev h

theorem traceCooperativeScope_append_iff {A B C : Type} (tr₁ tr₂ : Trace A B C) :
    TraceCooperativeScope (tr₁ ++ tr₂) ↔ TraceCooperativeScope tr₁ ∧ TraceCooperativeScope tr₂ := by
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (List.mem_append_left _ hev),
           fun ev hev => h ev (List.mem_append_right _ hev)⟩
  · rintro ⟨h1, h2⟩ ev hev
    rcases List.mem_append.mp hev with h | h
    · exact h1 ev h
    · exact h2 ev h

theorem traceScopeLocal_append_iff {A B C : Type} (tr₁ tr₂ : Trace A B C) :
    TraceScopeLocal (tr₁ ++ tr₂) ↔ TraceScopeLocal tr₁ ∧ TraceScopeLocal tr₂ := by
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (List.mem_append_left _ hev),
           fun ev hev => h ev (List.mem_append_right _ hev)⟩
  · rintro ⟨h1, h2⟩ ev hev
    rcases List.mem_append.mp hev with h | h
    · exact h1 ev h
    · exact h2 ev h

theorem tracePromiseOnly_append_iff {A B C : Type} (tr₁ tr₂ : Trace A B C) :
    TracePromiseOnly (tr₁ ++ tr₂) ↔ TracePromiseOnly tr₁ ∧ TracePromiseOnly tr₂ := by
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (List.mem_append_left _ hev),
           fun ev hev => h ev (List.mem_append_right _ hev)⟩
  · rintro ⟨h1, h2⟩ ev hev
    rcases List.mem_append.mp hev with h | h
    · exact h1 ev h
    · exact h2 ev h

-- ============================================================================
-- Two-Stage Conditional Theorems (Static Envelope → Runtime Trace Soundness!)
-- ============================================================================

/-- If every directional admitted by static envelope `env` is `SelfScoped`, and runtime trace
    `tr` stays within `env`, then `TraceSelfScoped tr` holds automatically! -/
theorem traceWithinEnvelope_implies_selfScoped {A B C : Type}
    {env : Directional A B C → Prop} {tr : Trace A B C}
    (hstat : ∀ d, env d → d.SelfScoped)
    (htr : TraceWithinEnvelope env tr) :
    TraceSelfScoped tr := by
  intro ev hev
  have he := htr ev hev
  unfold TraceEvent.withinEnvelope at he
  unfold TraceEvent.selfScoped
  cases hact : ev.action with
  | emit d => rw [hact] at he; exact hstat d he
  | withdraw _ => trivial
  | observe _ => trivial
  | act => trivial

theorem traceWithinEnvelope_implies_cooperativeScope {A B C : Type}
    {env : Directional A B C → Prop} {tr : Trace A B C}
    (hstat : ∀ d, env d → d.CooperativeScope)
    (htr : TraceWithinEnvelope env tr) :
    TraceCooperativeScope tr := by
  intro ev hev
  have he := htr ev hev
  unfold TraceEvent.withinEnvelope at he
  unfold TraceEvent.cooperativeScope
  cases hact : ev.action with
  | emit d => rw [hact] at he; exact hstat d he
  | withdraw _ => trivial
  | observe _ => trivial
  | act => trivial

theorem traceWithinEnvelope_implies_promiseOnly {A B C : Type}
    {env : Directional A B C → Prop} {tr : Trace A B C}
    (hstat : ∀ d, env d → d.isPromise)
    (htr : TraceWithinEnvelope env tr) :
    TracePromiseOnly tr := by
  intro ev hev
  have he := htr ev hev
  unfold TraceEvent.withinEnvelope at he
  unfold TraceEvent.promiseOnly
  cases hact : ev.action with
  | emit d => rw [hact] at he; exact hstat d he
  | withdraw _ => trivial
  | observe _ => trivial
  | act => trivial

/-- Specialization to a static `Agent`: if `ag.AllSelfScoped` and every emitted directional
    in `tr` belongs to `ag.dirs`, then `TraceSelfScoped tr` holds! -/
theorem agent_allSelfScoped_implies_trace {A B C : Type}
    {ag : Agent A B C} {tr : Trace A B C}
    (hstat : ag.AllSelfScoped)
    (htr : TraceWithinEnvelope (fun d => d ∈ ag.dirs) tr) :
    TraceSelfScoped tr :=
  traceWithinEnvelope_implies_selfScoped hstat htr

theorem agent_allCooperativeScope_implies_trace {A B C : Type}
    {ag : Agent A B C} {tr : Trace A B C}
    (hstat : ag.AllCooperativeScope)
    (htr : TraceWithinEnvelope (fun d => d ∈ ag.dirs) tr) :
    TraceCooperativeScope tr :=
  traceWithinEnvelope_implies_cooperativeScope hstat htr

theorem agent_promiseOnly_implies_trace {A B C : Type}
    {ag : Agent A B C} {tr : Trace A B C}
    (hstat : ag.PromiseOnly)
    (htr : TraceWithinEnvelope (fun d => d ∈ ag.dirs) tr) :
    TracePromiseOnly tr :=
  traceWithinEnvelope_implies_promiseOnly hstat htr

/-- If `ag.NonImpersonating`, every emitted directional in `tr` belongs to `ag.dirs`, and `tr`
    is `TraceNonImpersonating`, then every emitting actor in `tr` is a legitimate member of `ag`! -/
theorem agent_nonImpersonating_implies_trace_emitters_in_members {A B C : Type}
    {ag : Agent A B C} {tr : Trace A B C}
    (hstat : ag.NonImpersonating)
    (hni : TraceNonImpersonating tr)
    (htr : TraceWithinEnvelope (fun d => d ∈ ag.dirs) tr) :
    ∀ ev ∈ tr, ∀ d, ev.action = .emit d → ev.actor ∈ ag.members := by
  intro ev hev d hact
  have hd : d ∈ ag.dirs := by
    have he := htr ev hev
    unfold TraceEvent.withinEnvelope at he
    rw [hact] at he
    exact he
  have hsrc : d.source = ev.actor := by
    have hn := hni ev hev
    unfold TraceEvent.nonImpersonating at hn
    rw [hact] at hn
    exact hn
  rw [← hsrc]
  exact hstat d hd

/-- Preservation of an arbitrary directional invariant `P` into the post-run active snapshot! -/
theorem activeAfter_preserves {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {P : Directional A B C → Prop}
    {init : List (Directional A B C)} {tr : Trace A B C}
    (hinit : ∀ d ∈ init, P d)
    (htr : TraceWithinEnvelope P tr) :
    ∀ d ∈ activeAfter init tr, P d := by
  induction tr generalizing init with
  | nil => exact hinit
  | cons ev rest ih =>
    have hev : ev.withinEnvelope P := htr ev (List.mem_cons_self ..)
    have hrest : TraceWithinEnvelope P rest :=
      fun e he => htr e (List.mem_cons_of_mem ev he)
    simp only [activeAfter, List.foldl_cons]
    apply ih _ hrest
    intro d hd
    unfold activeStep at hd
    unfold TraceEvent.withinEnvelope at hev
    cases hact : ev.action with
    | emit d₀ =>
      simp only [hact] at hd hev
      rcases List.mem_cons.mp hd with rfl | hd₀
      · exact hev
      · exact hinit d hd₀
    | withdraw d₀ =>
      simp only [hact] at hd
      exact hinit d (List.mem_filter.mp hd).1
    | observe _ =>
      simp only [hact] at hd
      exact hinit d hd
    | act =>
      simp only [hact] at hd
      exact hinit d hd

/-- If a runtime trace satisfies `TraceSelfScoped tr`, then its post-run `snapshotAgent`
    statically satisfies `AllSelfScoped`! -/
theorem snapshotAgent_allSelfScoped {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {members : List A} {tr : Trace A B C}
    (h : TraceSelfScoped tr) :
    (snapshotAgent members tr).AllSelfScoped :=
  activeAfter_preserves (fun _ hmem => nomatch hmem) h

end Baugr
