/-
  CoffeeLean.CoffeeMachine — Compositional Internal Machine Superagent (`CoinBox + Dispenser + Display`)
-/
import Baugr
import CoffeeLean.Types
import CoffeeLean.CoinBox
import CoffeeLean.Dispenser
import CoffeeLean.Display

namespace CoffeeLean.CoffeeMachine

open Baugr CoffeeLean

def stage1 := Agent.compose CoinBox.agent Dispenser.agent
def agent  := Agent.compose stage1 Display.agent

baugr_prove_compose stage1 from CoinBox.agent + Dispenser.agent
baugr_prove_compose agent  from stage1        + Display.agent
baugr_prove_compose_rel stage1 from CoinBox.agent + Dispenser.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel agent  from stage1        + Display.agent   compat coffeeCompat satisfies coffeeSatisfies

/-- Exclusive valency (`+credit#1`): binds ONLY to `Dispenser`, never to passive `Display`. -/
theorem credit_offer_exclusive :
    ∀ d ∈ CoinBox.agent.dirs, IsExclusive coffeeCompatBool agent d := by decide

/-- `Display` is strictly passive inside `CoffeeMachine` (binding degree `0`). -/
theorem display_passive_inside_machine :
    ∀ d ∈ Display.agent.dirs, bindingDegree coffeeCompatBool agent d = 0 := by decide

end CoffeeLean.CoffeeMachine
