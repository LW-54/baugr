/-
  CoffeeV2.CoinBox — Per-Agent Formal Proof over Real Rust MIR (`coin_box_step`)
  Proves panic-freedom, overflow-safe saturating balance accounting, source/scope
  adherence, 6-layer `FullAutonomy`, and static Baugr properties.
-/
import Aeneas
import Baugr
import CoffeeAeneasCore
import CoffeeV2.Types

set_option maxHeartbeats 1000000

namespace CoffeeV2.CoinBox

open Baugr CoffeeV2

def offerToDir (e : coffee_aeneas_core.CreditOffer) : CoffeeDir :=
  { source := toBaugrAgent e.source
    kind   := toBaugrKind e.kind
    body   := .credit e.cents.val
    cond   := none
    target := [toBaugrAgent e.target]
    scope  := [toBaugrAgent e.source, toBaugrAgent e.target, .display] }

/-- **THEOREM 1 (Totality & Exact Accounting of Real Rust `coin_box_step`)**:
    For EVERY `state : CoinBoxState` and `ev : CoinEvent`, `coin_box_step` NEVER panics,
    NEVER overflows, emits a valid `.Offer` from `.CoinBox` to `.Dispenser`, and the
    emitted `cents` ALWAYS equals the updated `nextState.cents`! -/
theorem rust_coin_box_step_total
    (state : coffee_aeneas_core.CoinBoxState) (ev : coffee_aeneas_core.CoinEvent) :
    ∃ (e : coffee_aeneas_core.CreditOffer) (st' : coffee_aeneas_core.CoinBoxState),
      coffee_aeneas_core.coin_box_step state ev = Aeneas.Std.Result.ok (e, st') ∧
      e.source = .CoinBox ∧ e.kind = .Offer ∧ e.target = .Dispenser ∧
      e.cents = st'.cents ∧
      (offerToDir e).SelfScoped ∧ (offerToDir e).CooperativeScope := by
  unfold coffee_aeneas_core.coin_box_step
  cases ev with
  | InsertCoin amt =>
    let c := Aeneas.Std.core.num.U32.saturating_add state.cents amt
    refine ⟨{ source := .CoinBox, kind := .Offer, cents := c, target := .Dispenser },
            { cents := c }, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [c, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    · simp [offerToDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]
  | Deduct amt =>
    let c := Aeneas.Std.core.num.U32.saturating_sub state.cents amt
    refine ⟨{ source := .CoinBox, kind := .Offer, cents := c, target := .Dispenser },
            { cents := c }, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [c, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    · simp [offerToDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]
  | Noop =>
    refine ⟨{ source := .CoinBox, kind := .Offer, cents := state.cents, target := .Dispenser },
            state, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp [offerToDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]

/-- **THEOREM 2 (Exact Saturating Balance Transitions)**. -/
theorem rust_coin_box_insert (state : coffee_aeneas_core.CoinBoxState) (amt : Aeneas.Std.U32) :
    ∃ e, coffee_aeneas_core.coin_box_step state (.InsertCoin amt) =
      Aeneas.Std.Result.ok (e, { cents := Aeneas.Std.core.num.U32.saturating_add state.cents amt }) ∧
      e.cents = Aeneas.Std.core.num.U32.saturating_add state.cents amt := by
  unfold coffee_aeneas_core.coin_box_step
  let c := Aeneas.Std.core.num.U32.saturating_add state.cents amt
  exact ⟨{ source := .CoinBox, kind := .Offer, cents := c, target := .Dispenser },
         by simp only [c, Aeneas.Std.lift, Aeneas.Std.bind_ok], rfl⟩

theorem rust_coin_box_deduct (state : coffee_aeneas_core.CoinBoxState) (amt : Aeneas.Std.U32) :
    ∃ e, coffee_aeneas_core.coin_box_step state (.Deduct amt) =
      Aeneas.Std.Result.ok (e, { cents := Aeneas.Std.core.num.U32.saturating_sub state.cents amt }) ∧
      e.cents = Aeneas.Std.core.num.U32.saturating_sub state.cents amt := by
  unfold coffee_aeneas_core.coin_box_step
  let c := Aeneas.Std.core.num.U32.saturating_sub state.cents amt
  exact ⟨{ source := .CoinBox, kind := .Offer, cents := c, target := .Dispenser },
         by simp only [c, Aeneas.Std.lift, Aeneas.Std.bind_ok], rfl⟩

theorem rust_coin_box_step_source
    (state st' : coffee_aeneas_core.CoinBoxState) (ev : coffee_aeneas_core.CoinEvent)
    (e : coffee_aeneas_core.CreditOffer)
    (hok : coffee_aeneas_core.coin_box_step state ev = Aeneas.Std.Result.ok (e, st')) :
    (offerToDir e).source = .coinBox := by
  rcases rust_coin_box_step_total state ev with ⟨e', st'', hok', hsrc, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, _⟩
  simp only [offerToDir, hsrc, toBaugrAgent]

def coinBoxRustLocalStep :
    LocalStep CoffeeAgent CoffeeBody CoffeeCond coffee_aeneas_core.CoinBoxState :=
  fun state _fs nextState δ =>
    ∃ (ev : coffee_aeneas_core.CoinEvent) (e : coffee_aeneas_core.CreditOffer),
      coffee_aeneas_core.coin_box_step state ev = Aeneas.Std.Result.ok (e, nextState) ∧
      δ = { emitted := [offerToDir e], withdrawn := [] }

/-- **THEOREM 3 (6-Layer `FullAutonomy` on Real Rust `coin_box_step` MIR)**. -/
theorem full_autonomy {E : Type} :
    FullAutonomy .coinBox (coinBoxRustLocalStep.toAgentStep (E := E) .coinBox) :=
  localStep_fullAutonomy .coinBox coinBoxRustLocalStep (by
    rintro s fs s' δ ⟨ev, e, hok, rfl⟩
    have hsrc := rust_coin_box_step_source s s' ev e hok
    exact ⟨by intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact hsrc,
           (fun _ h => nomatch h)⟩)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .coinBox
    [ { source := .coinBox, kind := .offer, body := .credit 0, cond := none
        target := [.dispenser], scope := [.coinBox, .dispenser, .display] } ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

#print axioms rust_coin_box_step_total
#print axioms rust_coin_box_insert
#print axioms rust_coin_box_deduct
#print axioms full_autonomy

end CoffeeV2.CoinBox
