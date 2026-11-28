/-
  Baugr.Oracle.Main — Dev/CI Executable DRT Oracle (Cedar VGD, Baugr v0.8)
  Reads compact CASE blocks from stdin, evaluates them using the EXACT Lean 4
  specification (`evalGraph`, `projectSst`) with:
    - Plus/Minus Polarity, explicit BTreeSet-mirrored `target` & `scope`
    - Uniform `canObserve = inScope && noOpaqueWall` (zero special cases)
    - Non-boolean subjective assessments `α : Nat → Nat → Nat` (`V = Nat`, values 0..3!)
    - Deterministic `observes` & non-monotonic XOR/OR `eval` over `(other, Option Nat, V)`
    - Machine-checked tabulated evaluator `evalGraphTbl` (`lookupTbl_evalGraphTbl_eq`)
  and emits canonical sorted `BODIES` and `SST` lines for bit-for-bit Rust ↔ Lean DRT.
-/
import Baugr

namespace Baugr.Oracle

open Baugr

private def parseNat (s : String) : Nat :=
  s.toNat?.getD 0

private def parseAgentList (spec : String) : List Nat :=
  if spec == "-" then []
  else (spec.splitOn ",").map parseNat

private def parseAgentPred (spec : String) : Nat → Bool :=
  let ids := parseAgentList spec
  fun a => ids.contains a

private structure RawPromise where
  idx      : Nat
  promiser : Nat
  polarity : Polarity
  target   : Nat → Bool
  scope    : Nat → Bool
  seed     : Nat
  obsIds   : List Nat
  obsMode  : Nat -- 0 = explicit obsIds, 1 = explicit + Plus targeting promiser, 2 = explicit + Minus targeting promiser

private structure RawCase where
  numAgents  : Nat := 0
  parents    : List (Nat × Nat) := []
  opaques    : List Nat := []
  promises   : List RawPromise := []
  assess     : List (Nat × Nat × Nat) := [] -- (observer, promiseIdx, V: Nat)
  strata     : List (Nat × Nat) := []
  maxStratum : Nat := 0

private def insertSortedStr (x : String) : List String → List String
  | []      => [x]
  | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertSortedStr x ys

private def dedupSortStr (xs : List String) : List String :=
  xs.foldl (fun acc x => insertSortedStr x acc) []

private def fmtNode : SstNode Nat Nat → String
  | .agent   a => s!"t:{a}"
  | .promise p => s!"e:{p}"
  | .intent  p => s!"c:{p}"

private def fmtLink : LinkKind → String
  | .near        => "N"
  | .leadsTo     => "+L"
  | .follows     => "-L"
  | .contains    => "+C"
  | .containedBy => "-C"
  | .expresses   => "+E"
  | .expressedBy => "-E"

/-- Concrete tabulated evaluator mirroring `evalGraph` in O(|P|²), proved extensionally equal below. -/
private def lookupTbl {P B : Type} [DecidableEq P]
    (tbl : List (P × Option B)) (p : P) : Option B :=
  match tbl.find? (fun e => e.1 == p) with
  | some (_, v) => v
  | none        => none

private def tabState {A P B V : Type}
    (g : PromiseGraph A P B V) (S : State P B) : List (P × Option B) :=
  g.promises.map fun p => (p, S p)

private def evalGraphTbl {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V)
    (rank : P → Nat) : Nat → List (P × Option B)
  | 0 => tabState g (fun p => if p ∈ g.promises ∧ rank p = 0 then evalPromise g α (fun _ => none) p else none)
  | s + 1 =>
      let prevTbl := evalGraphTbl g α rank s
      let prev := lookupTbl prevTbl
      tabState g (fun p => if p ∈ g.promises ∧ rank p = s + 1 then evalPromise g α prev p else prev p)

private def Supported {A P B V : Type} (g : PromiseGraph A P B V) (S : State P B) : Prop :=
  ∀ p, p ∉ g.promises → S p = none

private theorem lookupTbl_tabState {A P B V : Type} [DecidableEq P]
    (g : PromiseGraph A P B V) (S : State P B) (hS : Supported g S) :
    lookupTbl (tabState g S) = S := by
  funext p
  unfold lookupTbl tabState
  cases h : (g.promises.map fun q => (q, S q)).find? (fun e => e.1 == p) with
  | some kv =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred : (kv.1 == p) = true := List.find?_some (p := fun e : P × Option B => e.1 == p) h
      rcases List.mem_map.mp hmem with ⟨q, _, hq⟩
      have hk : kv.1 = p := by simpa using hpred
      rw [← hq] at hk ⊢
      dsimp at hk ⊢
      rw [hk]
  | none =>
      have hnone := List.find?_eq_none.mp h
      have hnotmem : p ∉ g.promises := by
        intro hp
        have h1 := hnone (p, S p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp at h1
      exact (hS p hnotmem).symm

private theorem supported_evalGraph {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (rank : P → Nat) :
    ∀ s, Supported g (evalGraph g α rank s)
  | 0 => by
      intro p hp
      simp [evalGraph, hp]
  | s + 1 => by
      intro p hp
      simp only [evalGraph, hp, false_and, ↓reduceIte]
      exact supported_evalGraph g α rank s p hp

/-- Machine-checked soundness of the tabulated oracle evaluator (`0 sorryAx`). -/
theorem lookupTbl_evalGraphTbl_eq {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (rank : P → Nat) :
    ∀ s, lookupTbl (evalGraphTbl g α rank s) = evalGraph g α rank s
  | 0 => by
      simp only [evalGraphTbl]
      exact lookupTbl_tabState g (evalGraph g α rank 0) (supported_evalGraph g α rank 0)
  | s + 1 => by
      simp only [evalGraphTbl]
      rw [lookupTbl_evalGraphTbl_eq g α rank s]
      exact lookupTbl_tabState g (evalGraph g α rank (s + 1)) (supported_evalGraph g α rank (s + 1))

/-- Deterministic non-monotonic rule over `(otherIdx, Option Nat, V: Nat)` matching Rust DRT 1:1. -/
private def evalDrtRule (seed : Nat) (obs : List (Nat × Option Nat × Nat)) : Option Nat :=
  let acc := obs.foldl (fun a (_, bodyOpt, v) =>
    match bodyOpt with
    | some b => if v == 0 then a else ((a ^^^ (b + v)) ||| (v &&& 3)) &&& 15
    | none   => (a ^^^ (v + 1)) &&& 15) seed
  let out := acc &&& 15
  if out == 0 then none else some out

private def evalCase (caseIdx : Nat) (rc : RawCase) : Except String String :=
  let agents := List.range rc.numAgents
  let ps := rc.promises.reverse
  let findP (i : Nat) : Option RawPromise := ps.find? (fun p => p.idx == i)
  let cont : Containment Nat :=
    { parent   := fun a => (rc.parents.find? (fun p => p.1 == a)).map Prod.snd
      isOpaque := fun a => rc.opaques.contains a }
  let g : PromiseGraph Nat Nat Nat Nat :=
    { agents      := agents
      promises    := ps.map RawPromise.idx
      containment := cont
      promiser    := fun i => (findP i).map RawPromise.promiser |>.getD 0
      polarity    := fun i => (findP i).map RawPromise.polarity |>.getD .plus
      target      := fun i a => (findP i).map (fun p => p.target a) |>.getD false
      scope       := fun i a => (findP i).map (fun p => p.scope a) |>.getD false
      observes    := fun i j =>
        match findP i, findP j with
        | some pi, some pj =>
            pi.obsIds.contains j ||
            (pi.obsMode == 1 && pj.polarity == .plus && pj.target pi.promiser) ||
            (pi.obsMode == 2 && pj.polarity == .minus && pj.target pi.promiser)
        | _, _ => false
      eval        := fun i obs =>
        match findP i with
        | some pi => evalDrtRule pi.seed obs
        | none    => none }
  let α : Assessment Nat Nat Nat := fun obs pid =>
    match rc.assess.find? (fun e => e.1 == obs && e.2.1 == pid) with
    | some (_, _, v) => v
    | none           => 2 -- default healthy assessment value in 0..3
  let rank : Nat → Nat := fun pid => ((rc.strata.find? (fun p => p.1 == pid)).map Prod.snd).getD 0
  if !checkValidStratification g rank then
    Except.error s!"case {caseIdx}: Rust emitted INVALID stratification rank!"
  else if !(g.promises.all fun p => decide (rank p ≤ rc.maxStratum)) then
    Except.error s!"case {caseIdx}: Rust maxStratum {rc.maxStratum} does not bound all promise ranks!"
  else
    let stateTbl := evalGraphTbl g α rank rc.maxStratum
    let state := lookupTbl stateTbl
    let bodiesFmt := dedupSortStr (g.promises.filterMap fun pid =>
      match state pid with
      | some v => some s!"{pid}:{v}"
      | none   => none)
    let sst := projectSst g
    let sstFmt := dedupSortStr (sst.edges.map fun e =>
      s!"{fmtNode e.src}->{fmtLink e.kind}->{fmtNode e.dst}")
    let bLine := String.intercalate " " bodiesFmt
    let sLine := String.intercalate " " sstFmt
    Except.ok s!"BODIES {bLine}\nSST {sLine}\nEND_OUT\n"

private def processLines (lines : List String) : Except String String :=
  let rec go (idx : Nat) (cur : RawCase) (out : String) : List String → Except String String
    | [] => Except.ok out
    | raw :: rest =>
        let line := raw.trimAscii.toString
        if line.isEmpty then
          go idx cur out rest
        else if line == "END_CASE" then
          match evalCase idx cur with
          | Except.error err => Except.error err
          | Except.ok block  => go (idx + 1) {} (out ++ block) rest
        else
          let toks := (line.splitOn " ").filter (fun (s : String) => !s.isEmpty)
          match toks with
          | ["AGENTS", n] =>
              go idx { cur with numAgents := parseNat n } out rest
          | ["PARENT", c, p] =>
              go idx { cur with parents := (parseNat c, parseNat p) :: cur.parents } out rest
          | ["OPAQUE", a] =>
              go idx { cur with opaques := parseNat a :: cur.opaques } out rest
          | ["ASSESS", obs, pid, v] =>
              go idx { cur with assess := (parseNat obs, parseNat pid, parseNat v) :: cur.assess } out rest
          | ["STRATUM", pid, r] =>
              go idx { cur with strata := (parseNat pid, parseNat r) :: cur.strata } out rest
          | ["MAX_STRATUM", m] =>
              go idx { cur with maxStratum := parseNat m } out rest
          | ["PROMISE", idS, promS, polS, tgtS, scS, seedS, modeS, obsS] =>
              let rp : RawPromise :=
                { idx      := parseNat idS
                  promiser := parseNat promS
                  polarity := if polS == "+" then .plus else .minus
                  target   := parseAgentPred tgtS
                  scope    := parseAgentPred scS
                  seed     := parseNat seedS
                  obsMode  := parseNat modeS
                  obsIds   := parseAgentList obsS }
              go idx { cur with promises := rp :: cur.promises } out rest
          | _ => go idx cur out rest
  go 0 {} "" lines

end Baugr.Oracle

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let lines := input.splitOn "\n"
  match Baugr.Oracle.processLines lines with
  | Except.ok out => IO.print out
  | Except.error err =>
      IO.eprintln s!"baugr-oracle error: {err}"
      IO.Process.exit 1
