/-
  Baugr.Properties — Granular Three-Valued Verdict Bundles & Compositional Proof Lifting

  Collects exact lossless `Verdict` proof terms (`holds` | `violated` | `undetermined`)
  for every granular static, relational, realized, and dynamic trace property:
    - Zero false confidence: properties unprovable from observable promises alone
      (like `NoCovertChannels`) explicitly default to `Verdict.undetermined`, and can
      be upgraded natively when an adapter supplies a real isolation proof.
    - Compositional binary lifting (`composeVerdicts`): reuses already-proved local
      verdicts of `x` and `y` in O(1) via exact biconditionals (`compose_allSelfScoped_iff`,
      `compose_allCooperativeScope_iff`, `compose_promiseOnly_iff`), while re-checking
      genuinely boundary/emergent properties (`ClosedTargets`, `HasBinding`, `AllQuenched`)
      on `Agent.compose x y`.
    - Clean separation between static `AgentVerdicts` and post-run `TraceVerdicts`.
-/
import Baugr.Verdict
import Baugr.Core
import Baugr.Compose
import Baugr.Autonomy
import Baugr.Binding
import Baugr.Conditional
import Baugr.Valency
import Baugr.CoarseGrain
import Baugr.Trace

namespace Baugr

-- ============================================================================
-- Decidable Instances for Relational Properties (Observer-Parameterized)
-- ============================================================================

instance {A B C : Type} [DecidableEq A]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) : Decidable (HasBinding compat ag) := by
  unfold HasBinding
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) (d : Directional A B C) (c : C) :
    Decidable (SelfQuenched satisfies ag d c) := by
  unfold SelfQuenched
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) (d : Directional A B C) (c : C) :
    Decidable (AssistedQuenched satisfies compat ag d c) := by
  unfold AssistedQuenched
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) (d : Directional A B C) :
    Decidable (IsQuenched satisfies compat ag d) := by
  unfold IsQuenched
  cases d.cond <;> infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) :
    Decidable (AllQuenched satisfies compat ag) := by
  unfold AllQuenched
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) (d : Directional A B C) :
    Decidable (HasCompleteInfoFor satisfies ag d) := by
  unfold HasCompleteInfoFor
  cases d.cond <;> infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) :
    Decidable (CompleteInfo satisfies ag) := by
  unfold CompleteInfo
  infer_instance

-- ============================================================================
-- 1. Granular Local Agent Verdicts (Exact Proof-Carrying Outcomes)
-- ============================================================================

/-- Granular static verdicts for an arbitrary `Agent A B C` (atomic OR composed superagent). -/
structure AgentVerdicts (A B C : Type) (ag : Agent A B C) where
  allSelfScoped       : Verdict ag.AllSelfScoped
  allCooperativeScope : Verdict ag.AllCooperativeScope
  nonImpersonating    : Verdict ag.NonImpersonating
  promiseOnly         : Verdict ag.PromiseOnly
  closedTargets       : Verdict ag.ClosedTargets

/-- Evaluates all granular static properties of a single `Agent A B C`, returning exact
    `Verdict.holds` or `Verdict.violated` proof terms for each property independently. -/
def analyzeAgent {A B C : Type} [DecidableEq A] (ag : Agent A B C) : AgentVerdicts A B C ag :=
  { allSelfScoped       := Verdict.ofDecidable ag.AllSelfScoped
    allCooperativeScope := Verdict.ofDecidable ag.AllCooperativeScope
    nonImpersonating    := Verdict.ofDecidable ag.NonImpersonating
    promiseOnly         := Verdict.ofDecidable ag.PromiseOnly
    closedTargets       := Verdict.ofDecidable ag.ClosedTargets }

/-- Compositional binary lifting of `AgentVerdicts` across `Agent.compose x y`:
    - Reuses `allSelfScoped`, `allCooperativeScope`, and `promiseOnly` in O(1) via exact
      biconditionals (never re-scanning `compose x y`!).
    - Fast-paths `nonImpersonating` and `closedTargets` in O(1) when both hold, and checks
      the composed agent only when a boundary interaction might make `ClosedTargets` emerge. -/
def composeVerdicts {A B C : Type} [DecidableEq A]
    {x y : Agent A B C}
    (vx : AgentVerdicts A B C x) (vy : AgentVerdicts A B C y) :
    AgentVerdicts A B C (Agent.compose x y) :=
  { allSelfScoped       := (vx.allSelfScoped.and vy.allSelfScoped).mapIff
                             (Agent.compose_allSelfScoped_iff x y).symm
    allCooperativeScope := (vx.allCooperativeScope.and vy.allCooperativeScope).mapIff
                             (Agent.compose_allCooperativeScope_iff x y).symm
    nonImpersonating    := match vx.nonImpersonating, vy.nonImpersonating with
                           | .holds hx, .holds hy => .holds (Agent.compose_nonImpersonating hx hy)
                           | _,         _         => Verdict.ofDecidable (Agent.compose x y).NonImpersonating
    promiseOnly         := (vx.promiseOnly.and vy.promiseOnly).mapIff
                             (Agent.compose_promiseOnly_iff x y).symm
    closedTargets       := match vx.closedTargets, vy.closedTargets with
                           | .holds hx, .holds hy => .holds (Agent.compose_closedTargets_of_closed hx hy)
                           | _,         _         => Verdict.ofDecidable (Agent.compose x y).ClosedTargets }

-- ============================================================================
-- 2. Observer-Parameterized Relational & Emergent Verdicts
-- ============================================================================

/-- Granular verdicts for emergent relational properties parameterized by an observer's
    own body-compatibility `compat` and condition-satisfaction `satisfies` relations. -/
structure RelationalVerdicts (A B C : Type)
    (compat : B → B → Prop) (satisfies : B → C → Prop) (ag : Agent A B C) where
  hasBinding   : Verdict (HasBinding compat ag)
  allQuenched  : Verdict (AllQuenched satisfies compat ag)
  completeInfo : Verdict (CompleteInfo satisfies ag)

def analyzeRelational {A B C : Type} [DecidableEq A]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) : RelationalVerdicts A B C compat satisfies ag :=
  { hasBinding   := Verdict.ofDecidable (HasBinding compat ag)
    allQuenched  := Verdict.ofDecidable (AllQuenched satisfies compat ag)
    completeInfo := Verdict.ofDecidable (CompleteInfo satisfies ag) }

/-- Compositional lifting of relational verdicts across `Agent.compose x y`:
    - `hasBinding`: O(1) fast-path if either `x` or `y` already has a binding; otherwise
      checks for newly EMERGENT cross-boundary bindings!
    - `allQuenched` & `completeInfo`: O(1) fast-path if both hold; otherwise checks whether
      cross-boundary assisted quenching or support visibility emerged under `compose`! -/
def composeRelationalVerdicts {A B C : Type} [DecidableEq A]
    {compat : B → B → Prop} [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    {satisfies : B → C → Prop} [∀ b c, Decidable (satisfies b c)]
    {x y : Agent A B C}
    (rx : RelationalVerdicts A B C compat satisfies x)
    (ry : RelationalVerdicts A B C compat satisfies y) :
    RelationalVerdicts A B C compat satisfies (Agent.compose x y) :=
  { hasBinding   := match rx.hasBinding, ry.hasBinding with
                    | .holds hx, _         => .holds (hasBinding_compose_left hx)
                    | _,         .holds hy => .holds (hasBinding_compose_right hy)
                    | _,         _         => Verdict.ofDecidable (HasBinding compat (Agent.compose x y))
    allQuenched  := match rx.allQuenched, ry.allQuenched with
                    | .holds hx, .holds hy => .holds (compose_allQuenched hx hy)
                    | _,         _         => Verdict.ofDecidable (AllQuenched satisfies compat (Agent.compose x y))
    completeInfo := match rx.completeInfo, ry.completeInfo with
                    | .holds hx, .holds hy => .holds (compose_completeInfo hx hy)
                    | _,         _         => Verdict.ofDecidable (CompleteInfo satisfies (Agent.compose x y)) }

-- ============================================================================
-- 3. Honest Realized-System Verdicts (Zero False Confidence on Covert Channels)
-- ============================================================================

/-- Verdicts for a realized system `r : RealizedAgent A B C`:
    keeps `noCovertChannels` honestly `Verdict.undetermined` unless an adapter supplies
    an explicit isolation proof or refutation! -/
structure RealizedVerdicts (A B C : Type) (r : RealizedAgent A B C) where
  spec             : AgentVerdicts A B C r.spec
  noCovertChannels : Verdict (NoCovertChannels r)

/-- Default honest analysis from observable promises alone: `noCovertChannels := .undetermined`
    (justified formally by `noCovertChannels_independent_of_observable`). -/
def analyzeRealizedObservable {A B C : Type} [DecidableEq A]
    (r : RealizedAgent A B C) : RealizedVerdicts A B C r :=
  { spec             := analyzeAgent r.spec
    noCovertChannels := .undetermined }

/-- Adapters with stronger isolation guarantees (e.g. `#![no_std]` capability crate,
    WASI sandbox, or `verft` Linux mount/seccomp namespace proof) upgrade `noCovertChannels`
    natively by supplying a real Lean proof term! -/
def RealizedVerdicts.withIsolationProof {A B C : Type} {r : RealizedAgent A B C}
    (rv : RealizedVerdicts A B C r) (h : NoCovertChannels r) : RealizedVerdicts A B C r :=
  { rv with noCovertChannels := .holds h }

def RealizedVerdicts.withCovertRefutation {A B C : Type} {r : RealizedAgent A B C}
    (rv : RealizedVerdicts A B C r) (h : ¬NoCovertChannels r) : RealizedVerdicts A B C r :=
  { rv with noCovertChannels := .violated h }

-- ============================================================================
-- 4. Post-Run Dynamic Trace Verdicts (Cleanly Separate From Static Verdicts)
-- ============================================================================

/-- Granular proof-carrying verdicts for a finite runtime observational trace `tr`. -/
structure TraceVerdicts (A B C : Type) [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (tr : Trace A B C) where
  nonImpersonating : Verdict (TraceNonImpersonating tr)
  selfScoped       : Verdict (TraceSelfScoped tr)
  cooperativeScope : Verdict (TraceCooperativeScope tr)
  scopeLocal       : Verdict (TraceScopeLocal tr)
  promiseOnly      : Verdict (TracePromiseOnly tr)
  ordered          : Verdict (TraceOrdered tr)
  causalActive     : Verdict (TraceCausalActive tr)

/-- Evaluates every granular runtime invariant on trace `tr` with exact `holds` / `violated` proofs. -/
def analyzeTrace {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (tr : Trace A B C) : TraceVerdicts A B C tr :=
  { nonImpersonating := Verdict.ofDecidable (TraceNonImpersonating tr)
    selfScoped       := Verdict.ofDecidable (TraceSelfScoped tr)
    cooperativeScope := Verdict.ofDecidable (TraceCooperativeScope tr)
    scopeLocal       := Verdict.ofDecidable (TraceScopeLocal tr)
    promiseOnly      := Verdict.ofDecidable (TracePromiseOnly tr)
    ordered          := Verdict.ofDecidable (TraceOrdered tr)
    causalActive     := Verdict.ofDecidable (TraceCausalActive tr) }

/-- Compositional lifting of trace verdicts across trace concatenation `tr₁ ++ tr₂`:
    lifts all 5 local trace invariants in O(1) via exact biconditionals! -/
def composeTraceVerdicts {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {tr₁ tr₂ : Trace A B C}
    (v₁ : TraceVerdicts A B C tr₁) (v₂ : TraceVerdicts A B C tr₂) :
    TraceVerdicts A B C (tr₁ ++ tr₂) :=
  { nonImpersonating := (v₁.nonImpersonating.and v₂.nonImpersonating).mapIff
                          (traceNonImpersonating_append_iff tr₁ tr₂).symm
    selfScoped       := (v₁.selfScoped.and v₂.selfScoped).mapIff
                          (traceSelfScoped_append_iff tr₁ tr₂).symm
    cooperativeScope := (v₁.cooperativeScope.and v₂.cooperativeScope).mapIff
                          (traceCooperativeScope_append_iff tr₁ tr₂).symm
    scopeLocal       := (v₁.scopeLocal.and v₂.scopeLocal).mapIff
                          (traceScopeLocal_append_iff tr₁ tr₂).symm
    promiseOnly      := (v₁.promiseOnly.and v₂.promiseOnly).mapIff
                          (tracePromiseOnly_append_iff tr₁ tr₂).symm
    ordered          := Verdict.ofDecidable (TraceOrdered (tr₁ ++ tr₂))
    causalActive     := Verdict.ofDecidable (TraceCausalActive (tr₁ ++ tr₂)) }

end Baugr
