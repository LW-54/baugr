/-
  Baugr.Auto — Automatic Zero-Boilerplate Theorem Generator & Compositional Proof Reuser

  Provides Lean 4 commands that automatically generate and register REAL first-class
  kernel-verified Lean theorems (`P` or `¬P`, zero `Verdict`, zero `sorryAx`, zero `native_decide`):
    - `baugr_prove <agent>`
    - `baugr_prove_rel <agent> compat <c> satisfies <s>`
    - `baugr_prove_compose <composed> from <left> + <right>`
    - `baugr_prove_compose_rel <composed> from <left> + <right> compat <c> satisfies <s>`
    - `baugr_prove_trace <trace>`

  Compositional commands look up already-proved theorems for `<left>` and `<right>` directly
  from their independently compiled `.olean` modules and lift them in O(1) via the kernel's
  algebraic composition theorems, falling back to boundary checks ONLY where emergent
  properties (`ClosedTargets`, `HasBinding`, `AllQuenched`, `CompleteInfo`) can arise!
-/
import Lean
import Baugr.Kernel

namespace Baugr.Auto

open Lean Elab Command Term Meta

/-- Helper: registers a kernel-checked theorem and formats its exact signature + axioms. -/
private def registerTheorem (thmName : Name) (thmType proof : Expr) (tag : String) :
    TermElabM String := do
  let thmType ← instantiateMVars thmType
  let proof ← instantiateMVars proof
  addDecl (.thmDecl {
    name        := thmName
    levelParams := []
    type        := thmType
    value       := proof
  })
  let axioms ← collectAxioms thmName
  let axList := if axioms.isEmpty then "none" else ", ".intercalate (axioms.toList.map toString)
  let tyStr ← ppExpr thmType
  pure s!"  {thmName} : {tyStr}  [{tag}; axioms: {axList}]"

/-- Evaluates a decidable proposition `propExpr : Prop` and registers the exact kernel-checked
    theorem (`P` or `¬P`) directly into the Lean environment. -/
def proveAndRegister (baseName : Name) (suffix : String) (propExpr : Expr)
    (tag : String := "decided") : TermElabM String := do
  let propExpr ← instantiateMVars propExpr
  let decType := mkApp (mkConst ``Decidable) propExpr
  let decInst ← synthInstance decType
  let decBool := mkApp2 (mkConst ``Decidable.decide) propExpr decInst
  let reduced ← withTransparency .all <| whnf decBool
  if reduced.isConstOf ``Bool.true then
    let name := baseName ++ Name.mkSimple suffix
    let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let pf := mkApp3 (mkConst ``of_decide_eq_true) propExpr decInst reflTrue
    registerTheorem name propExpr pf tag
  else if reduced.isConstOf ``Bool.false then
    let name := baseName ++ Name.mkSimple s!"not_{suffix}"
    let notType := mkApp (mkConst ``Not) propExpr
    let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    let pf := mkApp3 (mkConst ``of_decide_eq_false) propExpr decInst reflFalse
    registerTheorem name notType pf tag
  else
    throwError "Baugr.Auto: could not reduce decidable proposition `{propExpr}` to true/false"

/-- Resolves a clean theorem-namespace prefix from an identifier syntax node. -/
def resolveBaseName (idStx : Ident) : CommandElabM Name := do
  let ns ← getCurrNamespace
  pure (ns ++ idStx.getId)

/-- Composes a biconditional property (`P (compose x y) ↔ P x ∧ P y`) in O(1) directly from
    child theorems in the environment (including theorems imported from separate `.olean` files!). -/
private def composeBicond (baseName leftFull rightFull : Name)
    (suffix : String) (iffName : Name)
    (leftId rightId : Ident) (propStx : Term) : TermElabM String := do
  let env ← getEnv
  let lPos := leftFull ++ Name.mkSimple suffix
  let lNeg := leftFull ++ Name.mkSimple s!"not_{suffix}"
  let rPos := rightFull ++ Name.mkSimple suffix
  let rNeg := rightFull ++ Name.mkSimple s!"not_{suffix}"
  let iffId := mkIdent iffName
  let propExpr ← elabTerm propStx (some (mkSort Level.zero))
  synthesizeSyntheticMVarsNoPostponing
  if env.contains lPos && env.contains rPos then
    let pfStx ← `(($iffId $leftId $rightId).mpr ⟨$(mkIdent lPos), $(mkIdent rPos)⟩)
    let pf ← elabTerm pfStx (some propExpr)
    synthesizeSyntheticMVarsNoPostponing
    registerTheorem (baseName ++ Name.mkSimple suffix) propExpr pf "composed O(1)"
  else if env.contains lNeg then
    let notExpr := mkApp (mkConst ``Not) propExpr
    let pfStx ← `(fun h => $(mkIdent lNeg) (($iffId $leftId $rightId).mp h).1)
    let pf ← elabTerm pfStx (some notExpr)
    synthesizeSyntheticMVarsNoPostponing
    registerTheorem (baseName ++ Name.mkSimple s!"not_{suffix}") notExpr pf "composed O(1)"
  else if env.contains rNeg then
    let notExpr := mkApp (mkConst ``Not) propExpr
    let pfStx ← `(fun h => $(mkIdent rNeg) (($iffId $leftId $rightId).mp h).2)
    let pf ← elabTerm pfStx (some notExpr)
    synthesizeSyntheticMVarsNoPostponing
    registerTheorem (baseName ++ Name.mkSimple s!"not_{suffix}") notExpr pf "composed O(1)"
  else
    proveAndRegister baseName suffix propExpr "boundary-checked"

/-- Composes a monotone conjunctive property (`P x → P y → P (compose x y)`) in O(1) when both
    children hold, falling back to a boundary check when emergence is possible! -/
private def composeMonotoneAnd (baseName leftFull rightFull : Name)
    (suffix : String) (liftName : Name)
    (propStx : Term) : TermElabM String := do
  let env ← getEnv
  let lPos := leftFull ++ Name.mkSimple suffix
  let rPos := rightFull ++ Name.mkSimple suffix
  let propExpr ← elabTerm propStx (some (mkSort Level.zero))
  synthesizeSyntheticMVarsNoPostponing
  if env.contains lPos && env.contains rPos then
    let pfStx ← `($(mkIdent liftName) $(mkIdent lPos) $(mkIdent rPos))
    let pf ← elabTerm pfStx (some propExpr)
    synthesizeSyntheticMVarsNoPostponing
    registerTheorem (baseName ++ Name.mkSimple suffix) propExpr pf "composed O(1)"
  else
    proveAndRegister baseName suffix propExpr "boundary-checked"

/-- Composes a disjunctive-monotone property (`P x → P (compose x y)` or `P y → P (compose x y)`)
    in O(1) when either child already holds, falling back to a boundary check for emergent cases! -/
private def composeMonotoneOr (baseName leftFull rightFull : Name)
    (suffix : String) (liftLeftName liftRightName : Name)
    (propStx : Term) : TermElabM String := do
  let env ← getEnv
  let lPos := leftFull ++ Name.mkSimple suffix
  let rPos := rightFull ++ Name.mkSimple suffix
  let propExpr ← elabTerm propStx (some (mkSort Level.zero))
  synthesizeSyntheticMVarsNoPostponing
  if env.contains lPos then
    let pfStx ← `($(mkIdent liftLeftName) $(mkIdent lPos))
    let pf ← elabTerm pfStx (some propExpr)
    synthesizeSyntheticMVarsNoPostponing
    registerTheorem (baseName ++ Name.mkSimple suffix) propExpr pf "composed O(1)"
  else if env.contains rPos then
    let pfStx ← `($(mkIdent liftRightName) $(mkIdent rPos))
    let pf ← elabTerm pfStx (some propExpr)
    synthesizeSyntheticMVarsNoPostponing
    registerTheorem (baseName ++ Name.mkSimple suffix) propExpr pf "composed O(1)"
  else
    proveAndRegister baseName suffix propExpr "boundary-checked"

-- ============================================================================
-- User-Facing Zero-Boilerplate Commands
-- ============================================================================

/-- Automatically proves & registers all 5 static Promise Theory properties
    (`AllSelfScoped`, `AllCooperativeScope`, `NonImpersonating`, `PromiseOnly`, `ClosedTargets`)
    — either `P` or `¬P` — as real Lean theorems for agent `<id>`. -/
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
    as real Lean theorems for agent `<id>`. -/
elab "baugr_prove_rel " id:ident " compat " compatFn:term " satisfies " satisfiesFn:term : command => do
  let base ← resolveBaseName id
  let lines ← liftTermElabM do
    let props : List (String × Term) :=
      [ ("hasBinding",   ← `(HasBinding $compatFn $id))
      , ("allQuenched",  ← `(AllQuenched $satisfiesFn $compatFn $id))
      , ("completeInfo", ← `(CompleteInfo $satisfiesFn $id)) ]
    let mut out : Array String := #[]
    for (suffix, stx) in props do
      let propExpr ← elabTerm stx (some (mkSort Level.zero))
      synthesizeSyntheticMVarsNoPostponing
      out := out.push (← proveAndRegister base suffix propExpr)
    pure out
  logInfo m!"baugr_prove_rel {id}:\n{"\n".intercalate lines.toList}"

/-- Modular O(1) proof composition: proves all 5 static properties of `<composed>` by directly
    reusing the already-proved theorems of `<left>` and `<right>` (including across independently
    compiled `.olean` modules!), boundary-checking ONLY when a property can emerge! -/
elab "baugr_prove_compose " target:ident " from " left:ident " + " right:ident : command => do
  let base ← resolveBaseName target
  let lines ← liftTermElabM do
    let leftFull ← resolveGlobalConstNoOverload left
    let rightFull ← resolveGlobalConstNoOverload right
    let mut out : Array String := #[]
    out := out.push (← composeBicond base leftFull rightFull
      "allSelfScoped" ``Agent.compose_allSelfScoped_iff left right
      (← `(Agent.AllSelfScoped $target)))
    out := out.push (← composeBicond base leftFull rightFull
      "allCooperativeScope" ``Agent.compose_allCooperativeScope_iff left right
      (← `(Agent.AllCooperativeScope $target)))
    out := out.push (← composeMonotoneAnd base leftFull rightFull
      "nonImpersonating" ``Agent.compose_nonImpersonating
      (← `(Agent.NonImpersonating $target)))
    out := out.push (← composeBicond base leftFull rightFull
      "promiseOnly" ``Agent.compose_promiseOnly_iff left right
      (← `(Agent.PromiseOnly $target)))
    out := out.push (← composeMonotoneAnd base leftFull rightFull
      "closedTargets" ``Agent.compose_closedTargets_of_closed
      (← `(Agent.ClosedTargets $target)))
    pure out
  logInfo m!"baugr_prove_compose {target} from {left} + {right}:\n{"\n".intercalate lines.toList}"

/-- Modular relational proof composition: lifts `HasBinding`, `AllQuenched`, and `CompleteInfo`
    in O(1) from `<left>` and `<right>` whenever possible, boundary-checking ONLY for newly
    emergent cross-boundary bindings or assisted quenching! -/
elab "baugr_prove_compose_rel " target:ident " from " left:ident " + " right:ident " compat " compatFn:term " satisfies " satisfiesFn:term : command => do
  let base ← resolveBaseName target
  let lines ← liftTermElabM do
    let leftFull ← resolveGlobalConstNoOverload left
    let rightFull ← resolveGlobalConstNoOverload right
    let mut out : Array String := #[]
    out := out.push (← composeMonotoneOr base leftFull rightFull
      "hasBinding" ``hasBinding_compose_left ``hasBinding_compose_right
      (← `(HasBinding $compatFn $target)))
    out := out.push (← composeMonotoneAnd base leftFull rightFull
      "allQuenched" ``compose_allQuenched
      (← `(AllQuenched $satisfiesFn $compatFn $target)))
    out := out.push (← composeMonotoneAnd base leftFull rightFull
      "completeInfo" ``compose_completeInfo
      (← `(CompleteInfo $satisfiesFn $target)))
    pure out
  logInfo m!"baugr_prove_compose_rel {target} from {left} + {right}:\n{"\n".intercalate lines.toList}"

/-- Automatically proves & registers all 7 runtime trace invariants
    (`TraceNonImpersonating`, `TraceSelfScoped`, `TraceCooperativeScope`,
     `TraceScopeLocal`, `TracePromiseOnly`, `TraceOrdered`, `TraceCausalActive`)
    — either `P` or `¬P` — as real Lean theorems for an independent trace file `<id>`. -/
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
