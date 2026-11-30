/-
  CoffeeLean.Display — Executable Passive ASCII-Art Observer (`scope \ target`) + Proofs
-/
import Baugr
import CoffeeLean.Types

namespace CoffeeLean.Display

open Baugr CoffeeLean

def dFrame (seq : Nat) : CoffeeDir :=
  { source := .display, kind := .offer, body := .frame seq
    cond := none, target := [.stdout], scope := [.display, .stdout] }

/-- Passive observer extracts credit, ready drinks, and last vended drink strictly from
    its own scope fragments (`fragmentsFor .display active`). -/
def observeState (active : List CoffeeDir) : Nat × (Drink → Bool) × Option Drink :=
  let frags := fragmentsFor .display active
  let credit := frags.foldl (fun acc d =>
    match d.kind, d.source, d.body with
    | .offer, .coinBox, .credit c => c
    | _, _, _ => acc) 0
  let ready : Drink → Bool := fun drink =>
    frags.any (fun d =>
      decide (d.kind = .offer ∧ d.source = .dispenser ∧ d.body = .drinkOffer drink))
  let lastVended := frags.foldl (fun acc d =>
    match d.kind, d.source, d.body with
    | .offer, .dispenser, .vended dr => some dr
    | _, _, _ => acc) none
  (credit, ready, lastVended)

def padRight (s : String) (width : Nat) : String :=
  if s.length >= width then s
  else s ++ String.ofList (List.replicate (width - s.length) ' ')

def formatCents (cents : Nat) : String :=
  let d := cents / 100
  let r := cents % 100
  let rStr := if r < 10 then s!"0{r}" else s!"{r}"
  s!"${d}.{rStr}"

def renderAscii (credit : Nat) (ready : Drink → Bool) (lastVended : Option Drink) : String :=
  let badge (d : Drink) := if ready d then "READY   " else "SOLD OUT"
  let creditPad := padRight (formatCents credit) 32
  let (c1, c2, c3, banner) := match lastVended with
    | some d => ("      ( (     ", "    .------.  ", "    |~~~~~~|] ", s!"Served hot {d.name}!")
    | none   => ("              ", "    .------.  ", "    |      |] ", "Insert coin & pick a drink.")
  let bannerPad := padRight banner 40
  String.intercalate "\n"
    [ "+-------------------------------------------+"
    , "|   COFFEE-LEAN (100% Proved Native Lean 4) |"
    , "+-------------------------------------------+"
    , s!"|  CREDIT: {creditPad} |"
    , s!"|  [1] Espresso  ($1.00)  [{badge .espresso}]        |"
    , s!"|  [2] Latte     ($1.50)  [{badge .latte}]        |"
    , s!"|  [3] Cocoa     ($1.20)  [{badge .cocoa}]        |"
    , "+----------------------+--------------------+"
    , "|    ______________    |  Commands:         |"
    , "|   |  __________  |   |   c [amt]  coin    |"
    , "|   | |__________| |   |   1/2/3    order   |"
    , "|   |     ||       |   |   r        restock |"
    , s!"|   |{c1}|   |   q        quit    |"
    , s!"|   |{c2}|   |                    |"
    , s!"|   |{c3}|   |                    |"
    , "|   |____'----'____|   |                    |"
    , "+----------------------+--------------------+"
    , s!"|  {bannerPad} |"
    , "+-------------------------------------------+" ]

def localStep : LocalStep CoffeeAgent CoffeeBody CoffeeCond Nat :=
  fun seq _ nextSeq δ =>
    nextSeq = seq + 1 ∧ δ = { emitted := [dFrame nextSeq], withdrawn := [dFrame seq] }

/-- `Display` NEVER emits any directional targeting `CoinBox`, `Dispenser`, or `Stdin`! -/
theorem display_never_targets_machine (seq : Nat) :
    .coinBox ∉ (dFrame seq).target ∧
    .dispenser ∉ (dFrame seq).target ∧
    .stdin ∉ (dFrame seq).target := by
  simp [dFrame]

theorem full_autonomy {E : Type} :
    FullAutonomy .display (localStep.toAgentStep (E := E) .display) :=
  localStep_fullAutonomy .display localStep (by
    rintro s fs s' δ ⟨_, rfl⟩
    exact ⟨by intro d hd; simp only [List.mem_singleton] at hd; subst hd; rfl,
           by intro d hd; simp only [List.mem_singleton] at hd; subst hd; rfl⟩)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .display [dFrame 1]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeLean.Display
