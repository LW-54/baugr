/-
  Baugr.Auto — Automatic Zero-Boilerplate Theorem Generator & Kernel-Verified Reporter

  Instead of forcing users to manually declare every theorem they care about (or squashing
  proofs into a lossy 3-valued `Verdict` enum), `Baugr.Auto` provides Lean 4 commands:
    - `baugr_prove <agent>`
    - `baugr_prove_rel <agent> <compat> <satisfies>`
    - `baugr_prove_trace <trace>`

  For every applicable property `P`, the command automatically determines whether `P` or `¬P`
  holds, synthesizes a pure kernel-checked proof term (ZERO `sorryAx`, ZERO `native_decide`!),
  registers the REAL first-class Lean `theorem` directly into the environment, and prints the
  exact theorem name, exact mathematical type, and exact axiom dependencies.
-/
import Lean
import Baugr.Kernel

namespace Baugr.Auto

open Lean Elab Command Term Meta

/-- Evaluates a decidable proposition `propExpr : Prop`, registers the exact kernel-checked
    theorem (`P` or `¬P`) directly into the Lean environment, and returns a formatted line
    showing the exact proved theorem name, type, and axiom dependencies. -/
def proveAndRegister (baseName : Name) (suffix : String) (propExpr : Expr) :
    TermElabM String := do
  let propExpr ← instantiateMVars propExpr
  let decType := mkApp (mkConst ``Decidable) propExpr
  let decInst ← synthInstance decType
  let decBool := mkApp2 (mkConst ``Decidable.decide) propExpr decInst
  let reduced ← withTransparency .all <| whnf decBool
  let (thmName, thmType, proof) ←
    if reduced.isConstOf ``Bool.true then
      let name := baseName ++ Name.mkSimple suffix
      let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let pf := mkApp3 (mkConst ``of_decide_eq_true) propExpr decInst reflTrue
      pure (name, propExpr, pf)
    else if reduced.isConstOf ``Bool.false then
      let name := baseName ++ Name.mkSimple s!"not_{suffix}"
      let notType := mkApp (mkConst ``Not) propExpr
      let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
      let pf := mkApp3 (mkConst ``of_decide_eq_false) propExpr decInst reflFalse
      pure (name, notType, pf)
    else
      throwError "Baugr.Auto: could not reduce decidable proposition `{propExpr}` to true/false"
  addDecl (.thmDecl {
    name        := thmName
    levelParams := []
    type        := thmType
    value       := proof
  })
  let axioms ← collectAxioms thmName
  let axList := if axioms.isEmpty then "none" else ", ".intercalate (axioms.toList.map toString)
  let tyStr ← ppExpr thmType
  pure s!"  {thmName} : {tyStr}  [axioms: {axList}]"

/-- Resolves a clean theorem-namespace prefix from an identifier syntax node. -/
def resolveBaseName (idStx : Ident) : CommandElabM Name := do
  let ns ← getCurrNamespace
  pure (ns ++ idStx.getId)

/-- Automatically proves & registers all 5 static Promise Theory properties
    (`AllSelfScoped`, `AllCooperativeScope`, `NonImpersonating`, `PromiseOnly`, `ClosedTargets`)
    — either `P` or `¬P` — as real Lean theorems for agent/superagent `<id>`. -/
elab "baugr_prove " id:ident : command => do
  let base ← resolveBaseName id
  let lines ← liftTermElabM do
    let props : List (String × Term) :=
      [ ("allSelfScoped",       ← `(Agent.AllSelfScoped $id))
      , ("allCooperativeScope", ← `(Agent.AllCooperativeScope $id))
      , ("nonImpersonating",    ← `(Agent.NonImpersonating $id))
      , ("promiseOnly",         ← `(Agent.PromiseOnly $id))
      , ("closedTargets",       ← `(Agent.ClosedTargets $id)) ]
    let mut out : Array String := #[]
    for (suffix, stx) in props do
      let propExpr ← elabTerm stx (some (mkSort Level.zero))
      synthesizeSyntheticMVarsNoPostponing
      out := out.push (← proveAndRegister base suffix propExpr)
    pure out
  logInfo m!"baugr_prove {id}:\n{"\n".intercalate lines.toList}"

/-- Automatically proves & registers all 3 observer-parameterized relational / emergent
    properties (`HasBinding`, `AllQuenched`, `CompleteInfo`) — either `P` or `¬P` —
    as real Lean theorems for agent/superagent `<id>`. -/
elab "baugr_prove_rel " id:ident " compat " compat:term " satisfies " satisfies:term : command => do
  let base ← resolveBaseName id
  let lines ← liftTermElabM do
    let props : List (String × Term) :=
      [ ("hasBinding",   ← `(HasBinding $compat $id))
      , ("allQuenched",  ← `(AllQuenched $satisfies $compat $id))
      , ("completeInfo", ← `(CompleteInfo $satisfies $id)) ]
    let mut out : Array String := #[]
    for (suffix, stx) in props do
      let propExpr ← elabTerm stx (some (mkSort Level.zero))
      synthesizeSyntheticMVarsNoPostponing
      out := out.push (← proveAndRegister base suffix propExpr)
    pure out
  logInfo m!"baugr_prove_rel {id}:\n{"\n".intercalate lines.toList}"

/-- Automatically proves & registers all 7 runtime trace invariants
    (`TraceNonImpersonating`, `TraceSelfScoped`, `TraceCooperativeScope`,
     `TraceScopeLocal`, `TracePromiseOnly`, `TraceOrdered`, `TraceCausalActive`)
    — either `P` or `¬P` — as real Lean theorems for trace `<id>`. -/
elab "baugr_prove_trace " id:ident : command => do
  let base ← resolveBaseName id
  let lines ← liftTermElabM do
    let props : List (String × Term) :=
      [ ("nonImpersonating", ← `(TraceNonImpersonating $id))
      , ("selfScoped",       ← `(TraceSelfScoped $id))
      , ("cooperativeScope", ← `(TraceCooperativeScope $id))
      , ("scopeLocal",       ← `(TraceScopeLocal $id))
      , ("promiseOnly",      ← `(TracePromiseOnly $id))
      , ("ordered",          ← `(TraceOrdered $id))
      , ("causalActive",     ← `(TraceCausalActive $id)) ]
    let mut out : Array String := #[]
    for (suffix, stx) in props do
      let propExpr ← elabTerm stx (some (mkSort Level.zero))
      synthesizeSyntheticMVarsNoPostponing
      out := out.push (← proveAndRegister base suffix propExpr)
    pure out
  logInfo m!"baugr_prove_trace {id}:\n{"\n".intercalate lines.toList}"

end Baugr.Auto
