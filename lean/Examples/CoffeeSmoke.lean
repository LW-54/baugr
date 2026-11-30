/-
  Examples.CoffeeSmoke — Modular Compositional Proof Smoke Test (Zero Hardcoded Traces!)

  Demonstrates:
    1. Per-agent independent proofs (`baugr_prove`, `baugr_prove_rel`)
    2. True O(1) modular proof composition (`baugr_prove_compose`, `baugr_prove_compose_rel`)
       reusing child agent proofs and boundary-checking ONLY emergent properties!
    3. Static trace-capability bridge theorems (proving that ANY trace staying within
       `coffeeWorld`'s envelope inherits `TraceSelfScoped` and `TraceCooperativeScope`!).
    4. Full 6-layer Operational Autonomy (`FullAutonomy`) on `coinBoxLocalStep`.
    5. Observer coarse-graining `coarseGrain` & `directoryOf`.

  Actual run traces are verified in completely independent trace files (`traces/run_*.lean`),
  NOT hardcoded here!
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

-- 1. Atomic agents proved independently
def restocker : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .restocker [dRestock]
def coinBox   : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .coinBox [dCreditOffer]
def dispenser : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .dispenser [dCreditAccept, dEspressoOffer]
def display   : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .display []
def buyer     : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .buyer [dEspressoAccept]

baugr_prove restocker
baugr_prove coinBox
baugr_prove dispenser
baugr_prove display
baugr_prove buyer

baugr_prove_rel coinBox   compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)
baugr_prove_rel dispenser compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)
baugr_prove_rel display   compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)

-- 2. True O(1) modular binary proof composition!
def coreMachine     := Agent.compose coinBox dispenser
def machineInternal := Agent.compose coreMachine display
def stockedMachine  := Agent.compose restocker machineInternal
def coffeeWorld     := Agent.compose stockedMachine buyer

baugr_prove_compose coreMachine     from coinBox        + dispenser
baugr_prove_compose machineInternal from coreMachine    + display
baugr_prove_compose stockedMachine  from restocker      + machineInternal
baugr_prove_compose coffeeWorld     from stockedMachine + buyer

baugr_prove_compose_rel coreMachine     from coinBox     + dispenser compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)
baugr_prove_compose_rel machineInternal from coreMachine + display   compat (fun b₁ b₂ => b₁ = b₂) satisfies (fun b c => b = c)

-- Auto-generated composed theorems are real first-class Lean proofs:
example : coffeeWorld.AllSelfScoped := coffeeWorld.allSelfScoped
example : ¬coffeeWorld.PromiseOnly := coffeeWorld.not_promiseOnly
example : coffeeWorld.ClosedTargets := coffeeWorld.closedTargets
example : AllQuenched (fun b c => b = c) (fun b₁ b₂ => b₁ = b₂) machineInternal := machineInternal.allQuenched

-- 3. Static Trace-Capability Bridge (holds for EVERY future run trace `tr`!)
theorem coffeeWorld_trace_selfScoped_capability
    (tr : Trace CoffeeAgent CoffeeBody CoffeeBody)
    (henv : TraceWithinEnvelope (fun d => d ∈ coffeeWorld.dirs) tr) :
    TraceSelfScoped tr :=
  agent_allSelfScoped_implies_trace coffeeWorld.allSelfScoped henv

theorem coffeeWorld_trace_cooperative_capability
    (tr : Trace CoffeeAgent CoffeeBody CoffeeBody)
    (henv : TraceWithinEnvelope (fun d => d ∈ coffeeWorld.dirs) tr) :
    TraceCooperativeScope tr :=
  agent_allCooperativeScope_implies_trace coffeeWorld.allCooperativeScope henv

-- 4. Full 6-layer Operational Autonomy (`FullAutonomy`) for an isolated `coinBox` state machine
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

-- 5. Observer coarse-graining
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

end Examples.CoffeeSmoke
