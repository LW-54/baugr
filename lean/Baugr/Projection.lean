/-
  Baugr.Projection — Canonical Functor Φ : PromiseGraph → Semantic Spacetime γ(3,4)
  Maps Agents ↦ Thing (t), Promises ↦ Event (e), Intents ↦ Concept (c).
-/
import Baugr.Spacetime
import Baugr.Promise

namespace Baugr

/-- Typed nodes in the canonical γ(3,4) Semantic Spacetime projection of a PromiseGraph. -/
inductive SstNode (A P : Type) where
  | agent   (a : A)
  | promise (p : P)
  | intent  (p : P)
  deriving DecidableEq, Repr

def sstNodeKind {A P : Type} : SstNode A P → NodeKind
  | .agent   _ => .thing
  | .promise _ => .event
  | .intent  _ => .concept

/-- Canonical functor Φ : PromiseGraph → SstGraph (SstNode A P).
    Every emitted edge obeys strict γ(3,4) typing by construction (`projectSst_wellFormed`). -/
def projectSst {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) : SstGraph (SstNode A P) :=
  let containmentEdges : List (SstEdge (SstNode A P)) :=
    g.agents.filterMap fun a =>
      match g.containment.parent a with
      | some s => some { src := .agent s, kind := .contains, dst := .agent a } -- t +C t
      | none   => none
  let participationEdges : List (SstEdge (SstNode A P)) :=
    g.promises.map fun p =>
      { src := .promise p, kind := .contains, dst := .agent (g.promiser p) } -- e +C t
  let expressionEdges : List (SstEdge (SstNode A P)) :=
    g.promises.flatMap fun p =>
      [ { src := .agent (g.promiser p), kind := .expresses, dst := .intent p }, -- t +E c
        { src := .promise p,            kind := .expresses, dst := .intent p }  -- e +E c
      ]
  let causalEdges : List (SstEdge (SstNode A P)) :=
    g.promises.flatMap fun p =>
      (deps g p).map fun d =>
        { src := .promise d, kind := .leadsTo, dst := .promise p } -- e +L e
  { kindOf := sstNodeKind
    edges  := containmentEdges ++ participationEdges ++ expressionEdges ++ causalEdges }

end Baugr
