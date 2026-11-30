/-
  CoffeeV2.CoffeeWorld — O(1) Top-Level Hybrid Composition
  Composes all 4 Rust-MIR agents (`Restocker`, `CoffeeMachine`) with the 2 I/O boundary
  agents (`Stdin`, `Stdout`) in O(1) + Valency & Coarse-Graining theorems!
-/
import Baugr
import CoffeeV2.Types
import CoffeeV2.Restocker
import CoffeeV2.CoffeeMachine
import CoffeeV2.Stdin
import CoffeeV2.Stdout

namespace CoffeeV2.CoffeeWorld

open Baugr CoffeeV2

def s1    := Agent.compose Restocker.agent CoffeeMachine.agent
def s2    := Agent.compose s1 Stdin.agent
def agent := Agent.compose s2 Stdout.agent

baugr_prove_compose s1    from Restocker.agent + CoffeeMachine.agent
baugr_prove_compose s2    from s1              + Stdin.agent
baugr_prove_compose agent from s2              + Stdout.agent

baugr_prove_compose_rel s1    from Restocker.agent + CoffeeMachine.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel s2    from s1              + Stdin.agent         compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel agent from s2              + Stdout.agent        compat coffeeCompat satisfies coffeeSatisfies

/-- Valency Exclusivity: ONLY ONE agent (`Dispenser`) offers Espresso. -/
theorem espresso_offer_exclusive :
    ∀ d ∈ Dispenser.agent.dirs,
      d.body = .drinkOffer .espresso → IsExclusive coffeeCompatBool agent d := by
  decide

inductive Coarse where | restocker | machine | terminal deriving DecidableEq, Repr

def zoom : CoffeeAgent → Coarse
  | .restocker => .restocker
  | .coinBox | .dispenser | .display => .machine
  | .stdin | .stdout => .terminal

/-- Coarse-graining: internal credit flow (`CoinBox -> Dispenser`) is strictly interior
    to `CoffeeMachine` (invisible outside the machine boundary!). -/
theorem credit_is_strictly_interior :
    ∀ d ∈ CoinBox.agent.dirs, d ∈ (directoryOf zoom agent).interiorDirs := by
  decide

/-- Coarse-graining: `Display -> Stdout` frames cross the `CoffeeMachine` boundary
    (strictly exterior!). -/
theorem display_frame_is_exterior :
    ∀ d ∈ Display.agent.dirs, d ∈ (directoryOf zoom agent).exteriorDirs := by
  decide

#print axioms espresso_offer_exclusive
#print axioms credit_is_strictly_interior
#print axioms display_frame_is_exterior

end CoffeeV2.CoffeeWorld
