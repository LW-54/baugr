/-
  Baugr.Autonomy — Six-Layer Granular Autonomy Hierarchy & Full Operational Autonomy

  Derived from:
    - Bergstra & Burgess (2008), "A Static Theory of Promises" (arXiv:0810.3294v5)
    - Bergstra & Burgess (2014), "Promises, Impositions, and other Directionals" (arXiv:1401.3381v1)

  Models a general multi-agent execution world `World A B C S E` with:
    - per-agent private state `priv : A → S`,
    - shared directional medium `active : List (Directional A B C)`,
    - unmodeled external environment / covert-channel state `env : E`.

  Decomposes autonomy into 6 independent, composable layers (`A1`–`A6`) whose conjunction
  is `FullAutonomy`:
    - A1 `StepNonImpersonating`: only emits/withdraws directionals with `source = a`.
    - A2 `ScopeLocalRead`: invariant under out-of-scope directionals (`a ∉ d.scope`).
    - A3 `PrivateReadIsolated`: invariant under other agents' private states (`b ≠ a`).
    - A4 `PrivateWriteIsolated`: never mutates another agent's private state (`b ≠ a`).
    - A5 `NoCovertEnvChannel`: neither reads nor writes unmodeled environment `env : E`.
    - A6 `NonCoercedStep`: factors through an opaque local transition `LocalStep` over
         `(priv a, fragmentsFor a active)` — impositions `!` are data, never obligations.

  Users prove whichever exact layers their implementation satisfies (e.g., A1+A2+A4 for
  a `std` Rust app, or all 6 / `FullAutonomy` for a `#![no_std]` or isolated `vend` agent).
-/
import Baugr.Core
import Baugr.Compose

namespace Baugr

-- ============================================================================
-- 1. Pure Fragmentation Locality Lemmas
-- ============================================================================

/-- Adding a directional whose scope excludes `obs` leaves `obs`'s fragment view unchanged. -/
theorem fragmentsFor_cons_out_of_scope {A B C : Type} [DecidableEq A]
    {obs : A} {d : Directional A B C} {dirs : List (Directional A B C)}
    (hnot : obs ∉ d.scope) :
    fragmentsFor obs (d :: dirs) = fragmentsFor obs dirs := by
  simp [fragmentsFor, hnot]

/-- Composing an agent `x` with an external agent `ext` whose directionals all exclude `obs`
    from their scopes leaves `obs`'s local view bit-for-bit identical. -/
theorem viewOf_compose_out_of_scope {A B C : Type} [DecidableEq A]
    {obs : A} {x ext : Agent A B C}
    (hout : ∀ d ∈ ext.dirs, obs ∉ d.scope) :
    (Agent.compose x ext).viewOf obs = x.viewOf obs := by
  rw [Agent.viewOf_compose]
  suffices h : ext.viewOf obs = [] by rw [h, List.append_nil]
  cases ext with
  | mk ms ds =>
    unfold Agent.viewOf fragmentsFor
    dsimp only at hout ⊢
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      have hd : obs ∉ d.scope := hout d (List.mem_cons_self ..)
      have hrest : ∀ d' ∈ rest, obs ∉ d'.scope :=
        fun d' hd' => hout d' (List.mem_cons_of_mem d hd')
      simp [List.filter, hd, ih hrest]

-- ============================================================================
-- 2. General Multi-Agent Execution World & Transition Model
-- ============================================================================

/-- Multi-agent execution world with per-agent private state `priv`, shared directional
    medium `active`, and arbitrary unmodeled environment / covert-channel state `env : E`. -/
structure World (A B C S E : Type) where
  priv   : A → S
  active : List (Directional A B C)
  env    : E

/-- Observable directional delta emitted/withdrawn by a single agent step. -/
structure StepDelta (A B C : Type) where
  emitted   : List (Directional A B C) := []
  withdrawn : List (Directional A B C) := []
  deriving DecidableEq, Repr

/-- Updates the active directional medium by removing `withdrawn` and prepending `emitted`. -/
def applyDelta {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (active : List (Directional A B C)) (δ : StepDelta A B C) : List (Directional A B C) :=
  δ.emitted ++ active.filter (fun d => decide (d ∉ δ.withdrawn))

/-- General relational transition of a single agent in `World` (supports nondeterminism,
    e.g. randomized restocking or asynchronous scheduling). -/
abbrev AgentStep (A B C S E : Type) :=
  World A B C S E → World A B C S E → StepDelta A B C → Prop

/-- Opaque black-box local transition of a single autonomous agent (`1401.3381v1` L330–333):
    relates ONLY `(ownState, visibleFragments)` to `(nextOwnState, ownDelta)`. -/
abbrev LocalStep (A B C S : Type) :=
  S → List (Directional A B C) → S → StepDelta A B C → Prop

/-- `CanProduce step a w s' δ` holds iff agent `a` can step from world `w` to some next world `w'`
    whose private state for `a` is `s'`, producing directional delta `δ`. -/
def CanProduce {A B C S E : Type} (step : AgentStep A B C S E) (a : A)
    (w : World A B C S E) (s' : S) (δ : StepDelta A B C) : Prop :=
  ∃ w', step w w' δ ∧ w'.priv a = s'

-- ============================================================================
-- 3. Six-Layer Granular Autonomy Hierarchy (`A1`–`A6` → `FullAutonomy`)
-- ============================================================================

/-- **Layer A1 — Authorship / Non-Impersonation**:
    every directional emitted or withdrawn by `a` carries `source = a`. -/
def StepNonImpersonating {A B C S E : Type} (a : A) (step : AgentStep A B C S E) : Prop :=
  ∀ w w' δ, step w w' δ →
    (∀ d ∈ δ.emitted, d.source = a) ∧ (∀ d ∈ δ.withdrawn, d.source = a)

/-- **Layer A2 — Scope-Local Perception (Read Locality)**:
    changing out-of-scope directionals (`a ∉ d.scope`) leaves `a`'s possible outcomes unchanged. -/
def ScopeLocalRead {A B C S E : Type} [DecidableEq A] (a : A) (step : AgentStep A B C S E) : Prop :=
  ∀ w₁ w₂ s' δ,
    w₁.priv = w₂.priv →
    w₁.env = w₂.env →
    fragmentsFor a w₁.active = fragmentsFor a w₂.active →
    CanProduce step a w₁ s' δ → CanProduce step a w₂ s' δ

/-- **Layer A3 — Private-State Read Isolation**:
    changing any other agent's private state `priv b` (`b ≠ a`) leaves `a`'s possible outcomes unchanged. -/
def PrivateReadIsolated {A B C S E : Type} (a : A) (step : AgentStep A B C S E) : Prop :=
  ∀ w₁ w₂ s' δ,
    w₁.priv a = w₂.priv a →
    w₁.active = w₂.active →
    w₁.env = w₂.env →
    CanProduce step a w₁ s' δ → CanProduce step a w₂ s' δ

/-- **Layer A4 — Private-State Write Isolation (Non-Coercive Mutation)**:
    `a`'s step never modifies any other agent's private state (`b ≠ a`). -/
def PrivateWriteIsolated {A B C S E : Type} (a : A) (step : AgentStep A B C S E) : Prop :=
  ∀ w w' δ, step w w' δ → ∀ b, b ≠ a → w'.priv b = w.priv b

/-- **Layer A5 — Zero Covert Environment Channel**:
    `a` neither reads from nor writes to unmodeled external environment state `env : E`. -/
def NoCovertEnvChannel {A B C S E : Type} (a : A) (step : AgentStep A B C S E) : Prop :=
  (∀ w₁ w₂ s' δ,
    w₁.priv = w₂.priv →
    w₁.active = w₂.active →
    CanProduce step a w₁ s' δ → CanProduce step a w₂ s' δ) ∧
  (∀ w w' δ, step w w' δ → w'.env = w.env)

/-- **Layer A6 — Non-Coerced Black-Box Step**:
    `a`'s transition factors through an opaque local relation over `(priv a, fragmentsFor a active)`
    and updates the medium strictly via `applyDelta`. Impositions `!` are read as data, never obligations. -/
def NonCoercedStep {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : A) (step : AgentStep A B C S E) : Prop :=
  ∃ localFn : LocalStep A B C S,
    ∀ w w' δ, step w w' δ →
      localFn (w.priv a) (fragmentsFor a w.active) (w'.priv a) δ ∧
      w'.active = applyDelta w.active δ

/-- **Full Operational Autonomy (`A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6`)**:
    complete end-to-end Bergstra–Burgess autonomy of agent `a`. -/
def FullAutonomy {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : A) (step : AgentStep A B C S E) : Prop :=
  StepNonImpersonating a step ∧
  ScopeLocalRead a step ∧
  PrivateReadIsolated a step ∧
  PrivateWriteIsolated a step ∧
  NoCovertEnvChannel a step ∧
  NonCoercedStep a step

-- ============================================================================
-- 4. Granular & Global Non-Interference Theorems
-- ============================================================================

/-- **Simultaneous Global Non-Interference from Layers `A2 + A3 + A5`**:
    Whenever `a` satisfies `ScopeLocalRead`, `PrivateReadIsolated`, and `NoCovertEnvChannel`,
    simultaneously perturbing ALL other agents' private states `priv b` (`b ≠ a`), ALL out-of-scope
    directionals, AND the external environment `env` leaves `a`'s possible `(s', δ)` outcomes
    bit-for-bit invariant! -/
theorem nonInterfering_of_layers {A B C S E : Type} [DecidableEq A]
    {a : A} {step : AgentStep A B C S E}
    (hA2 : ScopeLocalRead a step)
    (hA3 : PrivateReadIsolated a step)
    (hA5 : NoCovertEnvChannel a step)
    {w₁ w₂ : World A B C S E} {s' : S} {δ : StepDelta A B C}
    (hpriv : w₁.priv a = w₂.priv a)
    (hfrag : fragmentsFor a w₁.active = fragmentsFor a w₂.active) :
    CanProduce step a w₁ s' δ ↔ CanProduce step a w₂ s' δ := by
  have forward :
      ∀ (u v : World A B C S E),
        u.priv a = v.priv a →
        fragmentsFor a u.active = fragmentsFor a v.active →
        CanProduce step a u s' δ → CanProduce step a v s' δ := by
    intro u v hp hf hcan
    let m₁ : World A B C S E := { priv := v.priv, active := u.active, env := u.env }
    let m₂ : World A B C S E := { priv := v.priv, active := v.active, env := u.env }
    have h1 : CanProduce step a m₁ s' δ := hA3 u m₁ s' δ hp rfl rfl hcan
    have h2 : CanProduce step a m₂ s' δ := hA2 m₁ m₂ s' δ rfl rfl hf h1
    exact hA5.1 m₂ v s' δ rfl rfl h2
  exact ⟨forward w₁ w₂ hpriv hfrag, forward w₂ w₁ hpriv.symm hfrag.symm⟩

/-- Full autonomy immediately entails global non-interference. -/
theorem fullAutonomy_nonInterfering {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {a : A} {step : AgentStep A B C S E}
    (hfull : FullAutonomy a step)
    {w₁ w₂ : World A B C S E} {s' : S} {δ : StepDelta A B C}
    (hpriv : w₁.priv a = w₂.priv a)
    (hfrag : fragmentsFor a w₁.active = fragmentsFor a w₂.active) :
    CanProduce step a w₁ s' δ ↔ CanProduce step a w₂ s' δ :=
  nonInterfering_of_layers hfull.2.1 hfull.2.2.1 hfull.2.2.2.2.1 hpriv hfrag

/-- **Surprise-Directional Inertness (`0810.3294v5` L722–727)**:
    under Layer `A2` (`ScopeLocalRead`) alone, prepending a surprise directional `d`
    that targets `a` (`a ∈ d.target`) while excluding `a` from scope (`a ∉ d.scope`)
    has ZERO causal effect on `a`'s possible transitions! -/
theorem scopeLocalRead_surprise_inert {A B C S E : Type} [DecidableEq A]
    {a : A} {step : AgentStep A B C S E}
    (hA2 : ScopeLocalRead a step)
    (w : World A B C S E) (d : Directional A B C)
    (_htarget : a ∈ d.target) (hnot : a ∉ d.scope)
    (s' : S) (δ : StepDelta A B C) :
    CanProduce step a { w with active := d :: w.active } s' δ ↔
      CanProduce step a w s' δ := by
  have hf : fragmentsFor a (d :: w.active) = fragmentsFor a w.active :=
    fragmentsFor_cons_out_of_scope hnot
  exact ⟨hA2 _ _ s' δ rfl rfl hf, hA2 _ _ s' δ rfl rfl hf.symm⟩

-- ============================================================================
-- 5. Canonical Pure Black-Box Realization (Automatic `FullAutonomy`!)
-- ============================================================================

/-- Lifts any opaque local black-box transition `localFn : LocalStep A B C S` into a full
    world transition `AgentStep A B C S E` touching ONLY `priv a` and `active`. -/
def LocalStep.toAgentStep {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : A) (localFn : LocalStep A B C S) : AgentStep A B C S E :=
  fun w w' δ =>
    localFn (w.priv a) (fragmentsFor a w.active) (w'.priv a) δ ∧
    (∀ b, b ≠ a → w'.priv b = w.priv b) ∧
    w'.active = applyDelta w.active δ ∧
    w'.env = w.env

/-- Universal `FullAutonomy` theorem for ANY pure black-box local agent (e.g. `#![no_std]`
    or isolated `vend` agent) whose deltas only author directionals for itself! -/
theorem localStep_fullAutonomy {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : A) (localFn : LocalStep A B C S)
    (hauth : ∀ s fs s' δ, localFn s fs s' δ →
      (∀ d ∈ δ.emitted, d.source = a) ∧ (∀ d ∈ δ.withdrawn, d.source = a)) :
    FullAutonomy a (localFn.toAgentStep (E := E) a) := by
  have mkNext : ∀ (w₂ : World A B C S E) (s' : S) (δ : StepDelta A B C),
      localFn (w₂.priv a) (fragmentsFor a w₂.active) s' δ →
      CanProduce (localFn.toAgentStep (E := E) a) a w₂ s' δ := by
    intro w₂ s' δ hloc
    let w₂' : World A B C S E :=
      { priv   := fun b => if b = a then s' else w₂.priv b
        active := applyDelta w₂.active δ
        env    := w₂.env }
    refine ⟨w₂', ?_, by simp [w₂']⟩
    refine ⟨by simpa [w₂'] using hloc, ?_, rfl, rfl⟩
    intro b hne
    simp [w₂', hne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A1: StepNonImpersonating
    intro w w' δ hstep
    exact hauth _ _ _ _ hstep.1
  · -- A2: ScopeLocalRead
    intro w₁ w₂ s' δ hpriv _ hfrag ⟨w₁', hstep, hs'⟩
    apply mkNext w₂ s' δ
    rw [← hpriv, ← hfrag, ← hs']
    exact hstep.1
  · -- A3: PrivateReadIsolated
    intro w₁ w₂ s' δ hpriva hact _ ⟨w₁', hstep, hs'⟩
    apply mkNext w₂ s' δ
    rw [← hpriva, ← hact, ← hs']
    exact hstep.1
  · -- A4: PrivateWriteIsolated
    intro w w' δ hstep
    exact hstep.2.1
  · -- A5: NoCovertEnvChannel
    refine ⟨?_, fun w w' δ hstep => hstep.2.2.2⟩
    intro w₁ w₂ s' δ hpriv hact ⟨w₁', hstep, hs'⟩
    apply mkNext w₂ s' δ
    rw [← hpriv, ← hact, ← hs']
    exact hstep.1
  · -- A6: NonCoercedStep
    exact ⟨localFn, fun w w' δ hstep => ⟨hstep.1, hstep.2.2.1⟩⟩

/-- **Imposition Non-Obligation Theorem (`1401.3381v1` §1.2)**:
    there exists a `FullAutonomy` agent that ignores every imposition `!` (even when explicitly
    targeted and in scope!), proving impositions carry zero mandatory obligation. -/
def inertLocalStep {A B C S : Type} : LocalStep A B C S :=
  fun s _ s' δ => s' = s ∧ δ = { emitted := [], withdrawn := [] }

theorem inert_fullAutonomy {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : A) : FullAutonomy a (inertLocalStep.toAgentStep (B := B) (C := C) (S := S) (E := E) a) :=
  localStep_fullAutonomy a inertLocalStep (by
    rintro s fs s' δ ⟨_, rfl⟩
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)

theorem inert_ignores_imposition {A B C S E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : A) (w w' : World A B C S E) (δ : StepDelta A B C)
    (_dimp : Directional A B C) (_hkind : _dimp.isImposition)
    (_hin : _dimp ∈ w.active) (_htgt : a ∈ _dimp.target) (_hscp : a ∈ _dimp.scope)
    (hstep : inertLocalStep.toAgentStep a w w' δ) :
    w'.priv a = w.priv a ∧ δ.emitted = [] ∧ δ.withdrawn = [] := by
  rcases hstep.1 with ⟨hs', hδ⟩
  rw [hδ]
  exact ⟨hs', rfl, rfl⟩

-- ============================================================================
-- 6. Multi-Agent Interleaved Execution Preservation
-- ============================================================================

/-- Reflexive-transitive closure of stepping arbitrary agents in a multi-agent system. -/
inductive MultiStep {A B C S E : Type} (steps : A → AgentStep A B C S E) :
    World A B C S E → World A B C S E → Prop where
  | refl (w : World A B C S E) : MultiStep steps w w
  | step {w₁ w₂ w₃ : World A B C S E} (a : A) (δ : StepDelta A B C) :
      steps a w₁ w₂ δ → MultiStep steps w₂ w₃ → MultiStep steps w₁ w₃

/-- If every agent satisfies `NoCovertEnvChannel`, ANY interleaved multi-agent execution
    leaves the external environment `env` untouched! -/
theorem multiStep_preserves_env {A B C S E : Type}
    {steps : A → AgentStep A B C S E}
    (hA5 : ∀ a, NoCovertEnvChannel a (steps a))
    {w₁ w₂ : World A B C S E} (hrun : MultiStep steps w₁ w₂) :
    w₂.env = w₁.env := by
  induction hrun with
  | refl _ => rfl
  | step a δ hstep _ ih =>
    exact ih.trans ((hA5 a).2 _ _ _ hstep)

/-- If every other agent `b ≠ a` satisfies `PrivateWriteIsolated b`, then NO interleaved
    execution of other agents can ever mutate `a`'s private state! -/
inductive MultiStepWithout {A B C S E : Type} (excluded : A) (steps : A → AgentStep A B C S E) :
    World A B C S E → World A B C S E → Prop where
  | refl (w : World A B C S E) : MultiStepWithout excluded steps w w
  | step {w₁ w₂ w₃ : World A B C S E} (b : A) (δ : StepDelta A B C) :
      b ≠ excluded → steps b w₁ w₂ δ → MultiStepWithout excluded steps w₂ w₃ →
      MultiStepWithout excluded steps w₁ w₃

theorem multiStepWithout_preserves_private_state {A B C S E : Type}
    {a : A} {steps : A → AgentStep A B C S E}
    (hA4 : ∀ b, b ≠ a → PrivateWriteIsolated b (steps b))
    {w₁ w₂ : World A B C S E} (hrun : MultiStepWithout a steps w₁ w₂) :
    w₂.priv a = w₁.priv a := by
  induction hrun with
  | refl _ => rfl
  | step b δ hne hstep _ ih =>
    exact ih.trans (hA4 b hne _ _ _ hstep a hne.symm)

end Baugr
