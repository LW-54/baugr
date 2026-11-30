/-
  CoffeeV2.Types — Shared Domain Types & Bridges from Aeneas-Translated Rust MIR
-/
import Aeneas
import Baugr
import CoffeeAeneasCore

namespace CoffeeV2

open Baugr

inductive CoffeeAgent where
  | restocker | coinBox | dispenser | display | stdin | stdout
  deriving DecidableEq, Repr

inductive Drink where
  | espresso | latte | cocoa
  deriving DecidableEq, Repr

inductive CoffeeBody where
  | stock (drink : Drink) (qty : Nat)
  | coin (cents : Nat)
  | credit (cents : Nat)
  | deduct (cents : Nat)
  | drinkOffer (drink : Drink)
  | vended (drink : Drink)
  | restockReq
  | frame (seq : Nat)
  deriving DecidableEq, Repr

inductive CoffeeCond where
  | creditRequired
  deriving DecidableEq, Repr

def coffeeCompat : CoffeeBody → CoffeeBody → Prop
  | .credit _,      .credit _      => True
  | .drinkOffer d₁, .drinkOffer d₂ => d₁ = d₂
  | .vended d₁,     .vended d₂     => d₁ = d₂
  | .frame _,       .frame _       => True
  | _,              _              => False

instance (b₁ b₂ : CoffeeBody) : Decidable (coffeeCompat b₁ b₂) := by
  unfold coffeeCompat; cases b₁ <;> cases b₂ <;> infer_instance

def coffeeCompatBool (b₁ b₂ : CoffeeBody) : Bool := decide (coffeeCompat b₁ b₂)

def coffeeSatisfies : CoffeeBody → CoffeeCond → Prop
  | .credit _, .creditRequired => True
  | _,         _               => False

instance (b : CoffeeBody) (c : CoffeeCond) : Decidable (coffeeSatisfies b c) := by
  unfold coffeeSatisfies; cases b <;> cases c <;> infer_instance

abbrev CoffeeDir := Directional CoffeeAgent CoffeeBody CoffeeCond

-- Exact structural projections from Aeneas-translated Rust types (`coffee_aeneas_core`)
def toBaugrAgent : coffee_aeneas_core.CoreAgent → CoffeeAgent
  | .Restocker => .restocker
  | .CoinBox   => .coinBox
  | .Dispenser => .dispenser
  | .Display   => .display
  | .Stdin     => .stdin
  | .Stdout    => .stdout

def toBaugrKind : coffee_aeneas_core.CoreDirKind → DirKind
  | .Offer  => .offer
  | .Accept => .accept
  | .Impose => .impose

def toBaugrDrink : coffee_aeneas_core.CoreDrink → Drink
  | .Espresso => .espresso
  | .Latte    => .latte
  | .Cocoa    => .cocoa

end CoffeeV2
