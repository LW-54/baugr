/-
  CoffeeLean.Stdout — Autonomous Output Boundary Agent + Proofs
-/
import Baugr
import CoffeeLean.Types

namespace CoffeeLean.Stdout

open Baugr CoffeeLean

def dAcceptFrame : CoffeeDir :=
  { source := .stdout, kind := .accept, body := .frame 0
    cond := none, target := [.display], scope := [.stdout, .display] }

def dAcceptVended (d : Drink) : CoffeeDir :=
  { source := .stdout, kind := .accept, body := .vended d
    cond := none, target := [.dispenser], scope := [.stdout, .dispenser] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .stdout
    [ dAcceptFrame, dAcceptVended .espresso, dAcceptVended .latte, dAcceptVended .cocoa ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeLean.Stdout
