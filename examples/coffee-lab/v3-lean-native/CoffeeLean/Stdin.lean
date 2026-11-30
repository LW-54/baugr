/-
  CoffeeLean.Stdin — Autonomous Input Boundary Agent + Proofs
-/
import Baugr
import CoffeeLean.Types

namespace CoffeeLean.Stdin

open Baugr CoffeeLean

def dCoin (cents : Nat) : CoffeeDir :=
  { source := .stdin, kind := .impose, body := .coin cents
    cond := none, target := [.coinBox], scope := [.stdin, .coinBox] }

def dOrder (d : Drink) : CoffeeDir :=
  { source := .stdin, kind := .accept, body := .drinkOffer d
    cond := none, target := [.dispenser], scope := [.stdin, .dispenser, .display] }

def dRestockReq : CoffeeDir :=
  { source := .stdin, kind := .impose, body := .restockReq
    cond := none, target := [.restocker], scope := [.stdin, .restocker] }

def parseCmd (line : String) : Option UserCmd :=
  match line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
  | [] => none
  | cmd :: rest =>
    match cmd.toLower with
    | "c" | "coin" =>
      let amt := match rest with
        | a :: _ => a.toNat?.getD 100
        | [] => 100
      some (.coin amt)
    | "1" | "espresso" => some (.order .espresso)
    | "2" | "latte"    => some (.order .latte)
    | "3" | "cocoa"    => some (.order .cocoa)
    | "r" | "restock"  => some .restock
    | "h" | "help"     => some .help
    | "q" | "quit"     => some .quit
    | _ => none

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .stdin
    [ dCoin 100, dRestockReq
    , dOrder .espresso, dOrder .latte, dOrder .cocoa ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end CoffeeLean.Stdin
