/-
  CoffeeV2.Stdin — Per-Agent Formal Proof (I/O Boundary Agent)
-/
import Baugr
import CoffeeV2.Types

namespace CoffeeV2.Stdin

open Baugr CoffeeV2

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .stdin
    [ { source := .stdin, kind := .impose, body := .coin 0, cond := none
        target := [.coinBox], scope := [.stdin, .coinBox, .display] }
    , { source := .stdin, kind := .accept, body := .drinkOffer .espresso, cond := none
        target := [.dispenser], scope := [.stdin, .dispenser, .display] }
    , { source := .stdin, kind := .accept, body := .drinkOffer .latte, cond := none
        target := [.dispenser], scope := [.stdin, .dispenser, .display] }
    , { source := .stdin, kind := .accept, body := .drinkOffer .cocoa, cond := none
        target := [.dispenser], scope := [.stdin, .dispenser, .display] }
    , { source := .stdin, kind := .impose, body := .restockReq, cond := none
        target := [.restocker], scope := [.stdin, .restocker, .display] } ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeV2.Stdin
