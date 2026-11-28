/-
  Baugr.Thm.Autonomy — Law I (Non-Coercion / Axiom of Autonomy)
  Adding any external promise not voluntarily observed (or outside scope / behind an
  opaque wall) is unconditionally inert on `deps` and `evalPromise` for ANY `B` and `V`!
-/
import Baugr.Promise

namespace Baugr

/-- Helper: extending `g` by appending a new promise `p_new` to `g.promises` while preserving
    agents, containment, and existing promise semantics. -/
def extendPromise {A P B V : Type}
    (g : PromiseGraph A P B V) (p_new : P) : PromiseGraph A P B V :=
  { g with promises := p_new :: g.promises }

/-- LAW I (UNCONDITIONAL NON-COERCION):
    Extending a PromiseGraph with any fresh promise `p_new` that promise `p` does not
    observe (`canObserve g (g.promiser p) p_new && g.observes p p_new = false`) leaves
    `deps` and `evalPromise` for `p` bit-for-bit identical — for ANY body `B` and ANY assessment `V`! -/
theorem autonomy_unobserved_promise_inert {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (S : State P B) (p p_new : P)
    (hunobs : (canObserve g (g.promiser p) p_new && g.observes p p_new) = false) :
    evalPromise (extendPromise g p_new) α S p = evalPromise g α S p := by
  have hdeps : deps (extendPromise g p_new) p = deps g p := by
    simp only [deps, extendPromise, canObserve, inScope, List.filter_cons]
    simp only [canObserve, inScope] at hunobs
    rw [Bool.and_assoc, hunobs, Bool.and_false]
    rfl
  unfold evalPromise
  rw [hdeps]
  rfl

/-- Corollary (Out-of-Scope Imposition Inertness):
    Any promise `p_new` from another agent whose visibility scope excludes `p`'s promiser
    is unconditionally inert on `p`, even if `p.observes` were `fun _ _ => true`! -/
theorem autonomy_out_of_scope_inert {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (S : State P B) (p p_new : P)
    (hne : g.promiser p ≠ g.promiser p_new)
    (hout : g.scope p_new (g.promiser p) = false) :
    evalPromise (extendPromise g p_new) α S p = evalPromise g α S p := by
  apply autonomy_unobserved_promise_inert
  have hbeq : (g.promiser p == g.promiser p_new) = false := beq_false_of_ne hne
  simp [canObserve, inScope, hbeq, hout]

end Baugr
