/-
  CoffeeLean.Types — Shared Domain Types & Observer Relations (Zero Mathlib, Executable + Proved!)
-/
import Baugr

namespace CoffeeLean

open Baugr

inductive CoffeeAgent where
  | restocker | coinBox | dispenser | display | stdin | stdout
  deriving DecidableEq, Repr

inductive Drink where
  | espresso | latte | cocoa
  deriving DecidableEq, Repr

namespace Drink

def all : List Drink := [.espresso, .latte, .cocoa]

def name : Drink → String
  | .espresso => "espresso"
  | .latte    => "latte"
  | .cocoa    => "cocoa"

def price : Drink → Nat
  | .espresso => 100
  | .latte    => 150
  | .cocoa    => 120

end Drink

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

inductive UserCmd where
  | coin (cents : Nat)
  | order (drink : Drink)
  | restock
  | help
  | quit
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

end CoffeeLean
