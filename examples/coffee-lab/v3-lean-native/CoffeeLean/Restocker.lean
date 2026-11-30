/-
  CoffeeLean.Restocker — Executable Autonomous Agent + Full Proofs (0 sorryAx)
-/
import Baugr
import CoffeeLean.Types

namespace CoffeeLean.Restocker

open Baugr CoffeeLean

def nextSeed (seed : Nat) : Nat :=
  (seed * 6364136223846793005 + 1442695040888963407) % 4294967296

def stockQty (seed : Nat) : Nat :=
  (nextSeed seed % 3) + 1

def dStock (d : Drink) (qty : Nat) : CoffeeDir :=
  { source := .restocker, kind := .impose, body := .stock d qty
    cond := none, target := [.dispenser], scope := [.restocker, .dispenser] }

def restockerDirs (seed : Nat) : List CoffeeDir :=
  let s1 := nextSeed seed
  let s2 := nextSeed s1
  let s3 := nextSeed s2
  [ dStock .espresso (stockQty s1)
  , dStock .latte    (stockQty s2)
  , dStock .cocoa    (stockQty s3) ]

/-- Every pseudo-random restock quantity is strictly in `[1, 3]` (never 0!). -/
theorem stockQty_bounds (seed : Nat) : 1 ≤ stockQty seed ∧ stockQty seed ≤ 3 := by
  unfold stockQty
  omega

theorem dStock_adheres (d : Drink) (qty : Nat) :
    (dStock d qty).source = .restocker ∧
    (dStock d qty).SelfScoped ∧
    (dStock d qty).CooperativeScope := by
  simp [dStock, Directional.SelfScoped, Directional.CooperativeScope]

def localStep : LocalStep CoffeeAgent CoffeeBody CoffeeCond Nat :=
  fun seed _ nextSeed' δ =>
    nextSeed' = nextSeed (nextSeed (nextSeed seed)) ∧
    δ = { emitted := restockerDirs seed, withdrawn := [] }

/-- Full 6-layer `FullAutonomy` directly on the executable `Restocker` transition! -/
theorem full_autonomy {E : Type} :
    FullAutonomy .restocker (localStep.toAgentStep (E := E) .restocker) :=
  localStep_fullAutonomy .restocker localStep (by
    rintro s fs s' δ ⟨_, rfl⟩
    refine ⟨?_, (fun _ h => nomatch h)⟩
    intro d hd
    simp only [restockerDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> rfl)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .restocker [dStock .espresso 2, dStock .latte 2, dStock .cocoa 2]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeLean.Restocker
