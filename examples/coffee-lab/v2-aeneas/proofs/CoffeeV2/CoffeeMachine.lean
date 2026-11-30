/-
  CoffeeV2.CoffeeMachine — O(1) Composed Superagent Proof
  Composes the independently verified Rust-MIR agent `.olean` proofs
  (`CoinBox`, `Dispenser`, `Display`) in O(1) WITHOUT re-proving them,
  plus Valency exclusivity & Passive Observer theorems!
-/
import Baugr
import CoffeeV2.Types
import CoffeeV2.CoinBox
import CoffeeV2.Dispenser
import CoffeeV2.Display

namespace CoffeeV2.CoffeeMachine

open Baugr CoffeeV2

def core  := Agent.compose CoinBox.agent Dispenser.agent
def agent := Agent.compose core Display.agent

baugr_prove_compose core  from CoinBox.agent + Dispenser.agent
baugr_prove_compose agent from core          + Display.agent

baugr_prove_compose_rel core  from CoinBox.agent + Dispenser.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel agent from core          + Display.agent   compat coffeeCompat satisfies coffeeSatisfies

/-- Valency Exclusivity: ONLY ONE agent (`CoinBox`) offers credit to `Dispenser`. -/
theorem credit_offer_exclusive :
    ∀ d ∈ CoinBox.agent.dirs, IsExclusive coffeeCompatBool agent d := by
  decide

/-- Passive Observer inside the machine: `Display` NEVER targets any internal peer. -/
theorem display_passive_inside_machine :
    ∀ d ∈ Display.agent.dirs, ∀ a ∈ agent.members, a ∉ d.target := by
  decide

#print axioms credit_offer_exclusive
#print axioms display_passive_inside_machine

end CoffeeV2.CoffeeMachine
