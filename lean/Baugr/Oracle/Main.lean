/-
  Baugr.Oracle.Main — Dev/CI Executable DRT Oracle (Cedar VGD, Baugr v0.5)
  Reads compact CASE blocks from stdin, evaluates them using the EXACT Lean 4
  specification (`evalStratified`, `activeBindings`, `projectSst`) with:
    - Bitmask mutual-information BodyAlgebra (`b₁ ∩ b₂ = (o &&& u) ≠ 0`)
    - Optional static channel masks (`ruleCompat` mirroring `DeriveAlgebra::may_overlap`)
    - Unified 2-atom `Obs` (`P q | B q`), flat counting `Cond` (`M k n obs... | K k n cs... | N c`)
    - Unified 3-variant `Spec` (`FIXED`, `COND`, `DERIVED`) & `Scope` (`D` default vs explicit)
  and emits canonical sorted results to stdout for bit-for-bit Rust ↔ Lean differential testing.
-/
import Baugr

namespace Baugr.Oracle

open Baugr

/-- Bitmask mutual-information BodyAlgebra (`b₁ ∩ b₂ = o &&& u` when non-zero). -/
def bitmaskAlgebra : BodyAlgebra Nat Nat Nat :=
  { overlap := fun o u =>
      let m := o &&& u
      if m == 0 then none else some m }

/-- Deterministic non-trivial value-derivation function over unified 2-field `LocalObs`
    (`promises` and `bindings`, using XOR + OR to exercise non-monotonicity and value changes). -/
def deriveBitmask (seed : Nat) (obs : LocalObs Nat Nat Nat Nat Nat) : Option Nat :=
  let bodyVal : Body Nat Nat → Nat
    | .offer v => v
    | .use   v => v
  let acc1 := obs.promises.foldl (fun a (_, _, b) => a ||| bodyVal b) seed
  let acc2 := obs.bindings.foldl (fun a (_, _, _, pb, m) => (a ^^^ bodyVal pb) ||| m) acc1
  let out := acc2 &&& 7
  if out == 0 then none else some out

private def parseNat (s : String) : Nat :=
  s.toNat?.getD 0

private def parseAgentSet (spec : String) : AgentSet Nat :=
  if spec == "*" then
    fun _ => true
  else if spec == "-" then
    fun _ => false
  else
    let ids := (spec.splitOn ",").map parseNat
    fun a => ids.contains a

private def parseScope (spec : String) : Scope Nat :=
  if spec == "D" then .default else .explicit (parseAgentSet spec)

/-- Parses `n` unified 2-atom `Obs` entries (`P q | B q`) returning `(obsList, remainingTokens)`. -/
private def parseObsTokens : Nat → List String → List (Obs Nat) × List String
  | 0,     rest => ([], rest)
  | n + 1, "P" :: q :: rest =>
      let (os, rem) := parseObsTokens n rest
      (.promise (parseNat q) :: os, rem)
  | n + 1, "B" :: q :: rest =>
      let (os, rem) := parseObsTokens n rest
      (.bindings (parseNat q) :: os, rem)
  | _,     rest => ([], rest)

/-- Total fuel-bounded prefix-notation flat `Cond` parser (`T`, `F`, `M k n obs...`, `K k n cs...`, `N c`). -/
private def parseCondTokens : Nat → List String → Cond Nat × List String
  | 0, rest => (Cond.always, rest)
  | fuel + 1, toks =>
      match toks with
      | "T" :: rest => (Cond.always, rest)
      | "F" :: rest => (Cond.never, rest)
      | "M" :: k :: n :: rest =>
          let (os, rem) := parseObsTokens (parseNat n) rest
          (Cond.count (parseNat k) os, rem)
      | "N" :: rest =>
          let (inner, rem) := parseCondTokens fuel rest
          (Cond.not inner, rem)
      | "K" :: k :: n :: rest =>
          let rec go : Nat → List String → List (Cond Nat) × List String
            | 0,     ts => ([], ts)
            | m + 1, ts =>
                let (c, r1) := parseCondTokens fuel ts
                let (cs, r2) := go m r1
                (c :: cs, r2)
          let (cs, rem) := go (parseNat n) rest
          (Cond.atLeast (parseNat k) cs, rem)
      | rest => (Cond.always, rest)

private structure RawCase where
  numAgents  : Nat := 0
  parents    : List (Nat × Nat) := []
  opaques    : List Nat := []
  promises   : List (Promise Nat Nat Nat Nat Nat) := []
  chanMasks  : List (Nat × Nat) := []
  broken     : List (Nat × Nat) := []
  strata     : List (Nat × Nat) := []
  maxStratum : Nat := 0
  steps      : Nat := 1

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

private def lookupTbl {P O U : Type} [DecidableEq P]
    (tbl : List (P × Option (Body O U))) (pid : P) : Option (Body O U) :=
  match tbl.find? (fun e => e.1 == pid) with
  | some (_, v) => v
  | none        => none

private def tabState {A P O U M : Type}
    (sys : PromiseSystem A P O U M) (S : State P O U) : List (P × Option (Body O U)) :=
  sys.promises.map fun pr => (pr.id, S pr.id)

private def stratumIterTbl {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (s : Nat) (baseTbl : List (P × Option (Body O U))) :
    Nat → List (P × Option (Body O U))
  | 0 => tabState sys (fun pid => if rank pid < s then lookupTbl baseTbl pid else none)
  | n + 1 =>
      let prevTbl := stratumIterTbl sys α rank s baseTbl n
      tabState sys (stratumStep sys α rank s (lookupTbl baseTbl) (lookupTbl prevTbl))

private def evalStratifiedTbl {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (stepsPerStratum : Nat) : Nat → List (P × Option (Body O U))
  | 0 => stratumIterTbl sys α rank 0 [] stepsPerStratum
  | s + 1 =>
      let prevTbl := evalStratifiedTbl sys α rank stepsPerStratum s
      stratumIterTbl sys α rank (s + 1) prevTbl stepsPerStratum

private def Supported {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (S : State P O U) : Prop :=
  ∀ pid, sys.find? pid = none → S pid = none

private theorem lookupTbl_tabState {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (S : State P O U) (hS : Supported sys S) :
    lookupTbl (tabState sys S) = S := by
  funext pid
  unfold lookupTbl tabState
  cases h : (sys.promises.map fun pr => (pr.id, S pr.id)).find? (fun e => e.1 == pid) with
  | some kv =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred : (kv.1 == pid) = true := List.find?_some (p := fun e : P × Option (Body O U) => e.1 == pid) h
      rcases List.mem_map.mp hmem with ⟨pr, _, hpr⟩
      have hk : kv.1 = pid := by simpa using hpred
      rw [← hpr] at hk ⊢
      dsimp at hk ⊢
      rw [hk]
  | none =>
      have hnone := List.find?_eq_none.mp h
      have hsys : sys.find? pid = none := by
        unfold PromiseSystem.find?
        rw [List.find?_eq_none]
        intro pr hpr
        have h1 := hnone (pr.id, S pr.id) (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
        simpa using h1
      exact (hS pid hsys).symm

private theorem supported_stratumStep {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (s : Nat) (base S : State P O U)
    (hbase : Supported sys base) :
    Supported sys (stratumStep sys α rank s base S) := by
  intro pid hnone
  unfold stratumStep
  split
  · exact hbase pid hnone
  · split
    · unfold quenchStep; rw [hnone]
    · rfl

private theorem supported_stratumIter {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (s : Nat) (base : State P O U)
    (hbase : Supported sys base) :
    ∀ n, Supported sys (stratumIter sys α rank s base n)
  | 0 => by
      intro pid hnone
      simp only [stratumIter]
      split
      · exact hbase pid hnone
      · rfl
  | n + 1 => supported_stratumStep sys α rank s base _ hbase

private theorem supported_evalStratified {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (steps : Nat) :
    ∀ maxS, Supported sys (evalStratified sys α rank steps maxS)
  | 0 => supported_stratumIter sys α rank 0 (fun _ => none) (fun _ _ => rfl) steps
  | s + 1 => supported_stratumIter sys α rank (s + 1) _ (supported_evalStratified sys α rank steps s) steps

private theorem lookupTbl_stratumIterTbl_eq {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (s : Nat) (baseTbl : List (P × Option (Body O U)))
    (base : State P O U) (hEq : lookupTbl baseTbl = base) (hbase : Supported sys base) :
    ∀ n, lookupTbl (stratumIterTbl sys α rank s baseTbl n) = stratumIter sys α rank s base n
  | 0 => by
      simp only [stratumIterTbl, stratumIter, hEq]
      exact lookupTbl_tabState sys _ (supported_stratumIter sys α rank s base hbase 0)
  | n + 1 => by
      simp only [stratumIterTbl, stratumIter]
      rw [hEq, lookupTbl_stratumIterTbl_eq sys α rank s baseTbl base hEq hbase n]
      exact lookupTbl_tabState sys _ (supported_stratumStep sys α rank s base _ hbase)

/-- Machine-checked soundness of the tabulated oracle evaluator:
    `evalStratifiedTbl` is extensionally identical to `Baugr.evalStratified`. -/
theorem lookupTbl_evalStratifiedTbl_eq {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (steps : Nat) :
    ∀ maxS, lookupTbl (evalStratifiedTbl sys α rank steps maxS) = evalStratified sys α rank steps maxS
  | 0 => by
      simp only [evalStratifiedTbl, evalStratified]
      exact lookupTbl_stratumIterTbl_eq sys α rank 0 [] (fun _ => none)
        (by funext _; rfl) (fun _ _ => rfl) steps
  | s + 1 => by
      simp only [evalStratifiedTbl, evalStratified]
      exact lookupTbl_stratumIterTbl_eq sys α rank (s + 1)
        (evalStratifiedTbl sys α rank steps s) (evalStratified sys α rank steps s)
        (lookupTbl_evalStratifiedTbl_eq sys α rank steps s)
        (supported_evalStratified sys α rank steps s) steps

private def evalCase (caseIdx : Nat) (rc : RawCase) : Except String String :=
  let agents := List.range rc.numAgents
  let hierarchy : Hierarchy Nat :=
    { parent   := fun a => (rc.parents.find? (fun p => p.1 == a)).map Prod.snd
      isOpaque := fun a => rc.opaques.contains a }
  let maskOf (pid : Nat) : Nat :=
    ((rc.chanMasks.find? (fun p => p.1 == pid)).map Prod.snd).getD 7
  let sys : PromiseSystem Nat Nat Nat Nat Nat :=
    { agents     := agents
      promises   := rc.promises.reverse
      hierarchy  := hierarchy
      algebra    := bitmaskAlgebra
      ruleCompat := fun oid uid => (maskOf oid &&& maskOf uid) != 0 }
  let α : Assessment Nat Nat := fun obs pid => !(rc.broken.contains (obs, pid))
  let rank : Nat → Nat := fun pid => ((rc.strata.find? (fun p => p.1 == pid)).map Prod.snd).getD 0
  if !checkValidStratification sys rank then
    Except.error s!"case {caseIdx}: Rust emitted INVALID stratification rank!"
  else if !(sys.promises.all fun pr => decide (rank pr.id ≤ rc.maxStratum)) then
    Except.error s!"case {caseIdx}: Rust maxStratum {rc.maxStratum} does not bound all promise ranks!"
  else if rc.steps < sys.promises.length + 1 then
    Except.error s!"case {caseIdx}: steps {rc.steps} < |promises| + 1 ({sys.promises.length + 1})!"
  else
    let stateTbl := evalStratifiedTbl sys α rank rc.steps rc.maxStratum
    let state := lookupTbl stateTbl
    let bodiesFmt := dedupSortStr (sys.promises.filterMap fun pr =>
      match state pr.id with
      | some (.offer v) => some s!"{pr.id}:O:{v}"
      | some (.use   v) => some s!"{pr.id}:U:{v}"
      | none            => none)
    let bindingsRaw := activeBindings sys α state
    let bindingsFmt := dedupSortStr (bindingsRaw.filterMap fun (oid, uid) =>
      match sys.find? oid, sys.find? uid with
      | some po, some pu =>
          match runtimeOverlap sys state po pu with
          | some ov => some s!"{oid}:{uid}:{ov}"
          | none    => none
      | _, _ => none)
    let sst := projectSst sys
    let sstFmt := dedupSortStr (sst.edges.map fun e =>
      s!"{fmtNode e.src}->{fmtLink e.kind}->{fmtNode e.dst}")
    let qLine := String.intercalate " " bodiesFmt
    let bLine := String.intercalate " " bindingsFmt
    let sLine := String.intercalate " " sstFmt
    Except.ok s!"BODIES {qLine}\nBINDINGS {bLine}\nSST {sLine}\nEND_OUT\n"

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
          | ["BROKEN", obs, pid] =>
              go idx { cur with broken := (parseNat obs, parseNat pid) :: cur.broken } out rest
          | ["STRATUM", pid, r] =>
              go idx { cur with strata := (parseNat pid, parseNat r) :: cur.strata } out rest
          | ["MAX_STRATUM", m] =>
              go idx { cur with maxStratum := parseNat m } out rest
          | ["STEPS", s] =>
              go idx { cur with steps := parseNat s } out rest
          | ["FIXED", idS, promS, polS, tgtS, scS, bodyS] =>
              let pid := parseNat idS
              let bVal := parseNat bodyS
              let body := if polS == "O" then Body.offer (.fixed bVal) else Body.use (.fixed bVal)
              let pr : Promise Nat Nat Nat Nat Nat :=
                { id       := pid
                  promiser := parseNat promS
                  target   := parseAgentSet tgtS
                  scope    := parseScope scS
                  body     := body }
              go idx { cur with promises := pr :: cur.promises, chanMasks := (pid, bVal) :: cur.chanMasks } out rest
          | "COND" :: idS :: promS :: polS :: tgtS :: scS :: bodyS :: condToks =>
              let pid := parseNat idS
              let bVal := parseNat bodyS
              let (cond, _) := parseCondTokens (condToks.length + 1) condToks
              let body :=
                if polS == "O" then Body.offer (.conditional bVal cond)
                else Body.use (.conditional bVal cond)
              let pr : Promise Nat Nat Nat Nat Nat :=
                { id       := pid
                  promiser := parseNat promS
                  target   := parseAgentSet tgtS
                  scope    := parseScope scS
                  body     := body }
              go idx { cur with promises := pr :: cur.promises, chanMasks := (pid, bVal) :: cur.chanMasks } out rest
          | "DERIVED" :: idS :: promS :: polS :: tgtS :: scS :: seedS :: maskS :: obsCountS :: tailToks =>
              let pid := parseNat idS
              let seed := parseNat seedS
              let mask := parseNat maskS
              let (obs, _) := parseObsTokens (parseNat obsCountS) tailToks
              let body :=
                if polS == "O" then Body.offer (.derived obs (deriveBitmask seed))
                else Body.use (.derived obs (deriveBitmask seed))
              let pr : Promise Nat Nat Nat Nat Nat :=
                { id       := pid
                  promiser := parseNat promS
                  target   := parseAgentSet tgtS
                  scope    := parseScope scS
                  body     := body }
              go idx { cur with promises := pr :: cur.promises, chanMasks := (pid, mask) :: cur.chanMasks } out rest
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
