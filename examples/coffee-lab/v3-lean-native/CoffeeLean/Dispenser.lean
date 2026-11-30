/-
  CoffeeLean.Dispenser — Executable Autonomous Agent + Economic & Dynamic Withdrawal Proofs
-/
import Baugr
import CoffeeLean.Types

namespace CoffeeLean.Dispenser

open Baugr CoffeeLean

def dCreditAccept : CoffeeDir :=
  { source := .dispenser, kind := .accept, body := .credit 0
    cond := none, target := [.coinBox]
    scope := [.dispenser, .coinBox, .stdin, .display] }

def dDrinkOffer (d : Drink) : CoffeeDir :=
  { source := .dispenser, kind := .offer, body := .drinkOffer d
    cond := some .creditRequired, target := [.stdin]
    scope := [.dispenser, .stdin, .display] }

def dDeduct (cents : Nat) : CoffeeDir :=
  { source := .dispenser, kind := .impose, body := .deduct cents
    cond := none, target := [.coinBox], scope := [.dispenser, .coinBox] }

def dVended (d : Drink) : CoffeeDir :=
  { source := .dispenser, kind := .offer, body := .vended d
    cond := none, target := [.stdout], scope := [.dispenser, .stdout, .display] }

/-- Active drink offers derived directly from current physical stock (`stock d > 0`). -/
def activeDrinkOffers (stock : Drink → Nat) : List CoffeeDir :=
  (Drink.all.filter (fun d => decide (stock d > 0))).map dDrinkOffer

/-- **Dynamic Withdrawal Equivalence Theorem (Crown Jewel)**:
    For EVERY physical stock mapping `stock : Drink → Nat` and EVERY drink `d`,
    `+drink(d) | creditRequired` is active in the medium **IF AND ONLY IF** `stock d > 0`!
    The instant stock reaches 0, the offer is guaranteed withdrawn. -/
theorem dynamic_withdrawal_iff (stock : Drink → Nat) (d : Drink) :
    dDrinkOffer d ∈ activeDrinkOffers stock ↔ stock d > 0 := by
  unfold activeDrinkOffers
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨d', hd', heq⟩
    have hdeq : d' = d := by
      cases d' <;> cases d <;> simp [dDrinkOffer] at heq <;> rfl
    subst hdeq
    exact of_decide_eq_true (List.mem_filter.mp hd').2
  · intro hpos
    apply List.mem_map_of_mem
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true hpos⟩
    cases d <;> simp [Drink.all]

/-- Pure executable vending transition of `Dispenser`. -/
def vendStep (stock : Drink → Nat) (credit : Nat) (d : Drink) :
    Bool × (Drink → Nat) × List CoffeeDir :=
  if stock d > 0 ∧ credit ≥ d.price then
    let stock' : Drink → Nat := fun x => if x = d then stock x - 1 else stock x
    (true, stock', [dDeduct d.price, dVended d])
  else
    (false, stock, [])

/-- **No Free Drinks Theorem**: vending succeeds ONLY if `stock d > 0 ∧ credit ≥ d.price`! -/
theorem no_free_drinks (stock : Drink → Nat) (credit : Nat) (d : Drink) :
    (vendStep stock credit d).1 = true → stock d > 0 ∧ credit ≥ d.price := by
  unfold vendStep
  split
  · intro _; assumption
  · intro h; cases h

/-- **Exact Stock Conservation Theorem**: successful vending decrements `d`'s stock by
    EXACTLY 1 and leaves every other drink's stock untouched! -/
theorem exact_stock_conservation (stock : Drink → Nat) (credit : Nat) (d : Drink)
    (hvend : (vendStep stock credit d).1 = true) :
    (vendStep stock credit d).2.1 d + 1 = stock d ∧
    ∀ d', d' ≠ d → (vendStep stock credit d).2.1 d' = stock d' := by
  have hcond := no_free_drinks stock credit d hvend
  have hpos := hcond.1
  simp only [vendStep, hcond, and_self, ↓reduceIte]
  exact ⟨by omega, fun d' hne => by simp [hne]⟩

def localStep : LocalStep CoffeeAgent CoffeeBody CoffeeCond (Drink → Nat) :=
  fun stock _ nextStock δ =>
    ∃ (credit : Nat) (d : Drink),
      nextStock = (vendStep stock credit d).2.1 ∧
      δ = { emitted := (vendStep stock credit d).2.2, withdrawn := [] }

/-- Full 6-layer `FullAutonomy` directly on the executable `Dispenser` transition! -/
theorem full_autonomy {E : Type} :
    FullAutonomy .dispenser (localStep.toAgentStep (E := E) .dispenser) :=
  localStep_fullAutonomy .dispenser localStep (by
    rintro s fs s' δ ⟨credit, d, _, rfl⟩
    refine ⟨?_, (fun _ h => nomatch h)⟩
    intro x hx
    unfold vendStep at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · nomatch hx)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .dispenser
    [ dCreditAccept
    , dDeduct 100
    , dDrinkOffer .espresso, dVended .espresso
    , dDrinkOffer .latte,    dVended .latte
    , dDrinkOffer .cocoa,    dVended .cocoa ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeLean.Dispenser
