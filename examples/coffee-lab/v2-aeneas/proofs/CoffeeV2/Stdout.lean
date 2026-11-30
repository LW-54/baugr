/-
  CoffeeV2.Stdout — Per-Agent Formal Proof (I/O Boundary Agent)
-/
import Baugr
import CoffeeV2.Types

namespace CoffeeV2.Stdout

open Baugr CoffeeV2

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .stdout
    [ { source := .stdout, kind := .accept, body := .frame 0, cond := none
        target := [.display], scope := [.stdout, .display] } ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeV2.Stdout
