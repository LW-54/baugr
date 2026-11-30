/-
  Examples.CoffeeSmoke — End-to-End Smoke Test of Pure `Baugr` + Zero-Boilerplate `Baugr.Auto`

  Demonstrates:
    1. Zero manual theorem declarations: `baugr_prove`, `baugr_prove_rel`, `baugr_prove_trace`
       automatically generate real kernel-verified Lean theorems (`P` or `¬P`) for every
       agent, composition, and runtime trace!
    2. Using the auto-generated theorems directly by name as real first-class proofs.
    3. Full 6-layer operational autonomy (`FullAutonomy`) on a concrete `coinBox` state machine.
    4. Observer coarse-graining `coarseGrain` & `directoryOf`.
-/
import Baugr

namespace Examples.CoffeeSmoke

open Baugr

inductive CoffeeAgent where
  | restocker
  | coinBox
  | dispenser
  | display
  | buyer
  deriving DecidableEq, Repr

inductive CoffeeBody where
  | stock (drink : String)
  | credit
  | drink (name : String)
  | frame
  deriving DecidableEq, Repr

def dRestock : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .restocker, kind := .impose, body := .stock "espresso"
    target := [.dispenser], scope := [.restocker, .dispenser] }

def dCreditOffer : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .coinBox, kind := .offer, body := .credit
    target := [.dispenser], scope := [.coinBox, .dispenser, .display] }

def dCreditAccept : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .dispenser, kind := .accept, body := .credit
    target := [.coinBox], scope := [.dispenser, .coinBox, .buyer, .display] }

def dEspressoOffer : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .dispenser, kind := .offer, body := .drink "espresso"
    cond   := some .credit
    target := [.buyer], scope := [.dispenser, .buyer, .display] }

def dEspressoAccept : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .buyer, kind := .accept, body := .drink "espresso"
    target := [.dispenser], scope := [.buyer, .dispenser, .display] }

def restocker : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .restocker [dRestock]
def coinBox   : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .coinBox [dCreditOffer]
def dispenser : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .dispenser [dCreditAccept, dEspressoOffer]
def display   : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .display []
def buyer     : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .buyer [dEspressoAccept]

def machineInternal := Agent.compose (Agent.compose coinBox dispenser) display
def coffeeWorld     := Agent.compose (Agent.compose restocker machineInternal) buyer

-- 1. Automatic zero-boilerplate proofs for EVERY agent and EVERY composition!
baugr_prove coinBox
baugr_prove dispenser
baugr_prove machineInternal
baugr_prove coffeeWorld

baugr_prove_rel dispenser compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)
baugr_prove_rel machineInternal compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)

-- Proof that the auto-generated theorems are REAL first-class Lean theorems in the environment!
example : machineInternal.AllSelfScoped := machineInternal.allSelfScoped
example : ¬coffeeWorld.PromiseOnly := coffeeWorld.not_promiseOnly
example : ¬machineInternal.ClosedTargets := machineInternal.not_closedTargets
example : coffeeWorld.ClosedTargets := coffeeWorld.closedTargets
example : ¬AllQuenched (fun b c => b = c) (fun b₁ b₂ => b₁ = b₂) dispenser := dispenser.not_allQuenched
example : AllQuenched (fun b c => b = c) (fun b₁ b₂ => b₁ = b₂) machineInternal := machineInternal.allQuenched

-- 2. Full 6-layer Operational Autonomy (`FullAutonomy`) for an isolated `coinBox` state machine!
def coinBoxLocalStep : LocalStep CoffeeAgent CoffeeBody CoffeeBody Nat :=
  fun cents _ nextCents δ =>
    (nextCents = cents + 100 ∧ δ = { emitted := [dCreditOffer], withdrawn := [] }) ∨
    (nextCents = cents ∧ δ = { emitted := [], withdrawn := [] })

theorem coinBox_full_autonomy {E : Type} :
    FullAutonomy .coinBox (coinBoxLocalStep.toAgentStep (E := E) .coinBox) :=
  localStep_fullAutonomy .coinBox coinBoxLocalStep (by
    rintro s fs s' δ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact ⟨by simp [dCreditOffer], (fun _ h => nomatch h)⟩
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)

-- 3. Observer coarse-graining: collapse `{coinBox, dispenser, display}` into one `machine` grain!
inductive CoarseActor where
  | restocker
  | machine
  | buyer
  deriving DecidableEq, Repr

def zoomOut : CoffeeAgent → CoarseActor
  | .restocker => .restocker
  | .coinBox   => .machine
  | .dispenser => .machine
  | .display   => .machine
  | .buyer     => .buyer

example : (directoryOf zoomOut coffeeWorld).interiorDirs = [dCreditOffer, dCreditAccept] := rfl
example : (coarseGrain zoomOut coffeeWorld).dirs.length = 3 := rfl

-- 4. Automatic zero-boilerplate runtime trace proofs (good, impersonation, stale observation!)
def goodTrace : Trace CoffeeAgent CoffeeBody CoffeeBody :=
  [ { step := 1, actor := .restocker, action := .emit dRestock }
  , { step := 2, actor := .dispenser, action := .observe dRestock }
  , { step := 3, actor := .dispenser, action := .emit dEspressoOffer }
  , { step := 4, actor := .display,   action := .observe dEspressoOffer }
  , { step := 5, actor := .buyer,     action := .observe dEspressoOffer }
  , { step := 6, actor := .dispenser, action := .withdraw dEspressoOffer }
  ]

def badImpersonationTrace : Trace CoffeeAgent CoffeeBody CoffeeBody :=
  [ { step := 1, actor := .buyer, action := .emit dEspressoOffer } ]

def badStaleObserveTrace : Trace CoffeeAgent CoffeeBody CoffeeBody :=
  goodTrace ++ [ { step := 7, actor := .buyer, action := .observe dEspressoOffer } ]

baugr_prove_trace goodTrace
baugr_prove_trace badImpersonationTrace
baugr_prove_trace badStaleObserveTrace

example : TraceCausalActive goodTrace := goodTrace.causalActive
example : ¬TraceNonImpersonating badImpersonationTrace := badImpersonationTrace.not_nonImpersonating
example : ¬TraceCausalActive badStaleObserveTrace := badStaleObserveTrace.not_causalActive

end Examples.CoffeeSmoke
