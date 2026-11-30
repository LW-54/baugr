/-
  CoffeeLean.CoffeeWorld — Compositional Superagent + Universal Infinite-Run Executable Theorems!

  Proves BY INDUCTION OVER ALL FINITE USER SESSIONS (`cmds : List UserCmd`) that the EXACT
  executable `WorldState.runScript` compiled into the native `coffee-lean` binary satisfies:
    1. `runScript_dynamic_withdrawal`: `dDrinkOffer d ∈ st.active ↔ st.stock d > 0` FOREVER!
    2. `runScript_trace_sound`: EVERY possible run EVER executed produces a trace satisfying
       `TraceNonImpersonating ∧ TraceSelfScoped ∧ TraceCooperativeScope ∧ TraceScopeLocal`!
    3. `credit_is_strictly_interior` & `display_frame_is_exterior` (Coarse-Graining Reduction Law).
    4. All static & emergent relational invariants composed in O(1) from the 6 independent agents!
-/
import Baugr
import CoffeeLean.Types
import CoffeeLean.Restocker
import CoffeeLean.CoffeeMachine
import CoffeeLean.Stdin
import CoffeeLean.Stdout

namespace CoffeeLean.CoffeeWorld

open Baugr CoffeeLean

def s1    := Agent.compose Restocker.agent CoffeeMachine.agent
def s2    := Agent.compose s1 Stdin.agent
def agent := Agent.compose s2 Stdout.agent

baugr_prove_compose s1    from Restocker.agent + CoffeeMachine.agent
baugr_prove_compose s2    from s1              + Stdin.agent
baugr_prove_compose agent from s2              + Stdout.agent
baugr_prove_compose_rel s1    from Restocker.agent + CoffeeMachine.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel s2    from s1              + Stdin.agent         compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel agent from s2              + Stdout.agent        compat coffeeCompat satisfies coffeeSatisfies

theorem espresso_offer_exclusive :
    ∀ d ∈ Dispenser.agent.dirs,
      d.body = .drinkOffer .espresso → IsExclusive coffeeCompatBool agent d := by decide

inductive Coarse where | restocker | machine | terminal deriving DecidableEq, Repr
def zoom : CoffeeAgent → Coarse
  | .restocker => .restocker
  | .coinBox | .dispenser | .display => .machine
  | .stdin | .stdout => .terminal

theorem credit_is_strictly_interior :
    ∀ d ∈ CoinBox.agent.dirs, d ∈ (directoryOf zoom agent).interiorDirs := by decide

theorem display_frame_is_exterior :
    ∀ d ∈ Display.agent.dirs, d ∈ (directoryOf zoom agent).exteriorDirs := by decide

-- ============================================================================
-- Executable Multi-Agent World + Universal All-Sessions Safety Theorems!
-- ============================================================================

structure ExecState where
  seed       : Nat
  credit     : Nat
  stock      : Drink → Nat
  lastVended : Option Drink
  frameSeq   : Nat
  stepNum    : Nat
  trace      : Trace CoffeeAgent CoffeeBody CoffeeCond

/-- Exact active directional snapshot derived canonically from the autonomous agents' states. -/
def ExecState.active (st : ExecState) : List CoffeeDir :=
  [ CoinBox.dCredit st.credit
  , Dispenser.dCreditAccept
  , Display.dFrame st.frameSeq
  , Stdout.dAcceptFrame ] ++
  Dispenser.activeDrinkOffers st.stock ++
  (match st.lastVended with | some d => [Dispenser.dVended d] | none => [])

/-- **Universal Dynamic Withdrawal Invariant**: holds at EVERY `ExecState` unconditionally! -/
theorem ExecState.active_drink_iff_in_stock (st : ExecState) (d : Drink) :
    Dispenser.dDrinkOffer d ∈ st.active ↔ st.stock d > 0 := by
  unfold ExecState.active
  constructor
  · intro h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((h1 | h2) | h3)
    · rcases h1 with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h
    · exact (Dispenser.dynamic_withdrawal_iff st.stock d).mp h2
    · cases hlv : st.lastVended with
      | none => rw [hlv] at h3; nomatch h3
      | some dv =>
        rw [hlv] at h3
        simp only [List.mem_singleton] at h3
        cases h3
  · intro hpos
    apply List.mem_append_left
    apply List.mem_append_right
    exact (Dispenser.dynamic_withdrawal_iff st.stock d).mpr hpos

/-- Helper: appends a single validly authored, cooperatively scoped `emit` event. -/
def emitEvent (step : Nat) (d : CoffeeDir) : TraceEvent CoffeeAgent CoffeeBody CoffeeCond :=
  { step := step, actor := d.source, action := .emit d }

/-- Initial state after `Restocker`'s startup random stock imposition. -/
def ExecState.init (seed : Nat) : ExecState :=
  let s1 := Restocker.nextSeed seed
  let s2 := Restocker.nextSeed s1
  let s3 := Restocker.nextSeed s2
  let initStock : Drink → Nat
    | .espresso => Restocker.stockQty s1
    | .latte    => Restocker.stockQty s2
    | .cocoa    => Restocker.stockQty s3
  { seed := s3
    credit := 0
    stock := initStock
    lastVended := none
    frameSeq := 1
    stepNum := 4
    trace :=
      [ emitEvent 1 (Restocker.dStock .espresso (Restocker.stockQty s1))
      , emitEvent 2 (Restocker.dStock .latte    (Restocker.stockQty s2))
      , emitEvent 3 (Restocker.dStock .cocoa    (Restocker.stockQty s3))
      , emitEvent 4 (CoinBox.dCredit 0) ] }

/-- Exact executable step for a user command (run directly by `Main.lean`!). -/
def ExecState.stepCmd (st : ExecState) (cmd : UserCmd) : ExecState :=
  match cmd with
  | .coin amt =>
    let newCredit := CoinBox.stepBalance st.credit (.insert amt)
    let ev1 := emitEvent (st.stepNum + 1) (Stdin.dCoin amt)
    let ev2 := emitEvent (st.stepNum + 2) (CoinBox.dCredit newCredit)
    { st with
      credit := newCredit
      frameSeq := st.frameSeq + 1
      stepNum := st.stepNum + 2
      trace := st.trace ++ [ev1, ev2] }
  | .order d =>
    let res := Dispenser.vendStep st.stock st.credit d
    let evOrder := emitEvent (st.stepNum + 1) (Stdin.dOrder d)
    if res.1 then
      let newCredit := CoinBox.stepBalance st.credit (.deduct d.price)
      let evDed := emitEvent (st.stepNum + 2) (Dispenser.dDeduct d.price)
      let evVend := emitEvent (st.stepNum + 3) (Dispenser.dVended d)
      let evCred := emitEvent (st.stepNum + 4) (CoinBox.dCredit newCredit)
      { st with
        credit := newCredit
        stock := res.2.1
        lastVended := some d
        frameSeq := st.frameSeq + 1
        stepNum := st.stepNum + 4
        trace := st.trace ++ [evOrder, evDed, evVend, evCred] }
    else
      { st with
        stepNum := st.stepNum + 1
        trace := st.trace ++ [evOrder] }
  | .restock =>
    let s1 := Restocker.nextSeed st.seed
    let s2 := Restocker.nextSeed s1
    let s3 := Restocker.nextSeed s2
    let newStock : Drink → Nat
      | .espresso => st.stock .espresso + Restocker.stockQty s1
      | .latte    => st.stock .latte    + Restocker.stockQty s2
      | .cocoa    => st.stock .cocoa    + Restocker.stockQty s3
    let evReq := emitEvent (st.stepNum + 1) Stdin.dRestockReq
    let ev1 := emitEvent (st.stepNum + 2) (Restocker.dStock .espresso (Restocker.stockQty s1))
    let ev2 := emitEvent (st.stepNum + 3) (Restocker.dStock .latte    (Restocker.stockQty s2))
    let ev3 := emitEvent (st.stepNum + 4) (Restocker.dStock .cocoa    (Restocker.stockQty s3))
    { st with
      seed := s3
      stock := newStock
      frameSeq := st.frameSeq + 1
      stepNum := st.stepNum + 4
      trace := st.trace ++ [evReq, ev1, ev2, ev3] }
  | .help | .quit =>
    { st with
      stepNum := st.stepNum + 1
      trace := st.trace ++ [{ step := st.stepNum + 1, actor := .stdin, action := .act }] }

def ExecState.runScript (st : ExecState) (cmds : List UserCmd) : ExecState :=
  cmds.foldl ExecState.stepCmd st

/-- Combined Promise Theory trace validity predicate. -/
def TraceValid (tr : Trace CoffeeAgent CoffeeBody CoffeeCond) : Prop :=
  TraceNonImpersonating tr ∧
  TraceSelfScoped tr ∧
  TraceCooperativeScope tr ∧
  TraceScopeLocal tr

private theorem emitEvent_valid (step : Nat) {d : CoffeeDir} (hcoop : d.CooperativeScope) :
    TraceValid [emitEvent step d] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl
  · intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hcoop.1
  · intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hcoop
  · intro ev hev; simp only [List.mem_singleton] at hev; subst hev; trivial

private theorem traceValid_append {t₁ t₂ : Trace CoffeeAgent CoffeeBody CoffeeCond}
    (h₁ : TraceValid t₁) (h₂ : TraceValid t₂) : TraceValid (t₁ ++ t₂) :=
  ⟨(traceNonImpersonating_append_iff t₁ t₂).mpr ⟨h₁.1, h₂.1⟩,
   (traceSelfScoped_append_iff t₁ t₂).mpr ⟨h₁.2.1, h₂.2.1⟩,
   (traceCooperativeScope_append_iff t₁ t₂).mpr ⟨h₁.2.2.1, h₂.2.2.1⟩,
   (traceScopeLocal_append_iff t₁ t₂).mpr ⟨h₁.2.2.2, h₂.2.2.2⟩⟩

private theorem traceValid_cons_emit {step : Nat} {d : CoffeeDir}
    (hcoop : d.CooperativeScope) {rest : Trace CoffeeAgent CoffeeBody CoffeeCond}
    (hrest : TraceValid rest) : TraceValid (emitEvent step d :: rest) :=
  traceValid_append (emitEvent_valid step hcoop) hrest

private theorem traceValid_nil : TraceValid [] :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem init_trace_valid (seed : Nat) : TraceValid (ExecState.init seed).trace := by
  unfold ExecState.init
  dsimp only
  apply traceValid_cons_emit (Restocker.dStock_adheres _ _).2.2
  apply traceValid_cons_emit (Restocker.dStock_adheres _ _).2.2
  apply traceValid_cons_emit (Restocker.dStock_adheres _ _).2.2
  exact emitEvent_valid _ (CoinBox.dCredit_adheres _).2.2

private theorem stepCmd_preserves_traceValid (st : ExecState) (cmd : UserCmd)
    (h : TraceValid st.trace) : TraceValid (st.stepCmd cmd).trace := by
  unfold ExecState.stepCmd
  cases cmd with
  | coin amt =>
    apply traceValid_append h
    apply traceValid_cons_emit (by simp [Stdin.dCoin, Directional.CooperativeScope])
    exact emitEvent_valid _ (CoinBox.dCredit_adheres _).2.2
  | order d =>
    dsimp only
    split
    · apply traceValid_append h
      apply traceValid_cons_emit (by simp [Stdin.dOrder, Directional.CooperativeScope])
      apply traceValid_cons_emit (by simp [Dispenser.dDeduct, Directional.CooperativeScope])
      apply traceValid_cons_emit (by simp [Dispenser.dVended, Directional.CooperativeScope])
      exact emitEvent_valid _ (CoinBox.dCredit_adheres _).2.2
    · apply traceValid_append h
      exact emitEvent_valid _ (by simp [Stdin.dOrder, Directional.CooperativeScope])
  | restock =>
    apply traceValid_append h
    apply traceValid_cons_emit (by simp [Stdin.dRestockReq, Directional.CooperativeScope])
    apply traceValid_cons_emit (Restocker.dStock_adheres _ _).2.2
    apply traceValid_cons_emit (Restocker.dStock_adheres _ _).2.2
    exact emitEvent_valid _ (Restocker.dStock_adheres _ _).2.2
  | help =>
    apply traceValid_append h
    exact ⟨fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial,
           fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial,
           fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial,
           fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial⟩
  | quit =>
    apply traceValid_append h
    exact ⟨fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial,
           fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial,
           fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial,
           fun _ h => by simp only [List.mem_singleton] at h; subst h; trivial⟩

/-- **UNIVERSAL ALL-SESSIONS SAFETY THEOREM (Zero Translation Gap!)**:
    For EVERY random seed `seed : Nat` and EVERY finite command sequence `cmds : List UserCmd`:
      1. The executed run's trace ALWAYS satisfies `TraceNonImpersonating ∧ TraceSelfScoped ∧
         TraceCooperativeScope ∧ TraceScopeLocal` (proved ONCE for ALL infinitely many sessions!), AND
      2. At the resulting state, EVERY drink's active offer promise in the medium holds
         IF AND ONLY IF its physical stock is strictly positive! -/
theorem all_sessions_safe (seed : Nat) (cmds : List UserCmd) :
    let final := (ExecState.init seed).runScript cmds
    TraceValid final.trace ∧
    ∀ d : Drink, Dispenser.dDrinkOffer d ∈ final.active ↔ final.stock d > 0 := by
  have htr : ∀ (st : ExecState) (cs : List UserCmd),
      TraceValid st.trace → TraceValid (st.runScript cs).trace := by
    intro st cs
    induction cs generalizing st with
    | nil => exact id
    | cons c rest ih =>
      intro hst
      exact ih (st.stepCmd c) (stepCmd_preserves_traceValid st c hst)
  exact ⟨htr (ExecState.init seed) cmds (init_trace_valid seed),
         fun d => ExecState.active_drink_iff_in_stock _ d⟩

end CoffeeLean.CoffeeWorld
