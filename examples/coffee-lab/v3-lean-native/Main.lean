/-
  Main — Native Executable ASCII-Art Coffee Machine CLI Compiled Directly From Proved Lean 4!
-/
import CoffeeLean

open CoffeeLean CoffeeLean.CoffeeWorld CoffeeLean.Display CoffeeLean.Stdin

def printFrame (st : ExecState) : IO Unit := do
  let (credit, ready, lastVended) := observeState st.active
  IO.println ""
  IO.println (renderAscii credit ready lastVended)

def parseArgs (args : List String) (seed : Nat) (script : Option String) :
    Nat × Option String :=
  match args with
  | "--seed" :: s :: rest   => parseArgs rest (s.toNat?.getD seed) script
  | "--script" :: sc :: rest => parseArgs rest seed (some sc)
  | _ :: rest               => parseArgs rest seed script
  | []                      => (seed, script)

partial def repl (st : ExecState) : IO Unit := do
  IO.print "\ncoffee-lean> "
  (← IO.getStdout).flush
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return ()
  match parseCmd line with
  | some .quit => return ()
  | some .help =>
    IO.println "Commands: c [cents] | 1 (espresso) | 2 (latte) | 3 (cocoa) | r (restock) | q (quit)"
    repl st
  | some cmd =>
    let st' := st.stepCmd cmd
    printFrame st'
    repl st'
  | none =>
    IO.println "Unknown command. Try: c 100, 1, 2, 3, r, h, q"
    repl st

def main (args : List String) : IO Unit := do
  let (seed, scriptOpt) := parseArgs args 42 none
  let mut st := ExecState.init seed
  printFrame st
  match scriptOpt with
  | some sc =>
    for raw in sc.splitOn ";" do
      match parseCmd raw with
      | some .quit => break
      | some cmd =>
        st := st.stepCmd cmd
        printFrame st
      | none => pure ()
  | none => repl st
