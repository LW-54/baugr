/-
  CoffeeLean.CoinBox — Executable Autonomous Agent + Balance & FullAutonomy Proofs
-/
import Baugr
import CoffeeLean.Types

namespace CoffeeLean.CoinBox

open Baugr CoffeeLean

def dCredit (cents : Nat) : CoffeeDir :=
  { source := .coinBox, kind := .offer, body := .credit cents
    cond := none, target := [.dispenser], scope := [.coinBox, .dispenser, .display] }

inductive CoinEvent where
  | insert (amt : Nat)
  | deduct (amt : Nat)
  | noop
  deriving DecidableEq, Repr

def stepBalance (cents : Nat) : CoinEvent → Nat
  | .insert amt => cents + amt
  | .deduct amt => cents - amt
  | .noop       => cents

theorem stepBalance_insert (c a : Nat) : stepBalance c (.insert a) = c + a := rfl
theorem stepBalance_deduct_ge {c a : Nat} (h : a ≤ c) : stepBalance c (.deduct a) + a = c := by
  simp only [stepBalance]; omega

theorem dCredit_adheres (c : Nat) :
    (dCredit c).source = .coinBox ∧
    (dCredit c).SelfScoped ∧
    (dCredit c).CooperativeScope := by
  simp [dCredit, Directional.SelfScoped, Directional.CooperativeScope]

def localStep : LocalStep CoffeeAgent CoffeeBody CoffeeCond Nat :=
  fun cents _ nextCents δ =>
    ∃ ev : CoinEvent,
      nextCents = stepBalance cents ev ∧
      δ = { emitted := [dCredit nextCents], withdrawn := [dCredit cents] }

theorem full_autonomy {E : Type} :
    FullAutonomy .coinBox (localStep.toAgentStep (E := E) .coinBox) :=
  localStep_fullAutonomy .coinBox localStep (by
    rintro s fs s' δ ⟨_, _, rfl⟩
    exact ⟨by intro d hd; simp only [List.mem_singleton] at hd; subst hd; rfl,
           by intro d hd; simp only [List.mem_singleton] at hd; subst hd; rfl⟩)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .coinBox [dCredit 0]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeLean.CoinBox
