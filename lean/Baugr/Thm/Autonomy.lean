/-
  Baugr.Thm.Autonomy — Law I (True Non-Coercion / Axiom of Autonomy & Target Enforcement)
  Backed by the Bilateral Promise Law (`canDepend`), proving unconditionally over ANY `B` and `V`:
    1. `autonomy_unobserved_promise_inert`: unobserved or inadmissible additions are inert
    2. `autonomy_out_of_scope_inert`: external out-of-scope promises are inert (even if `observes = true`)
    3. `autonomy_unaccepted_offer_inert`: external same-polarity impositions (`+` vs `+`, or `-` vs `-`)
       are UNCONDITIONALLY inert (even in full scope, even targeting `promiser p`, even if `observes = true`!)
    4. `autonomy_untargeted_imposition_inert`: external promises lacking mutual `target` (`promiser p ∉ target d`
       or `promiser d ∉ target p`) are UNCONDITIONALLY inert (even in `scope` and even if `observes = true`!)
-/
import Baugr.Promise

namespace Baugr

/-- Helper: extending `g` by prepending a new promise `p_new` to `g.promises` while preserving
    agents, containment, and existing promise semantics. -/
def extendPromise {A P B V : Type}
    (g : PromiseGraph A P B V) (p_new : P) : PromiseGraph A P B V :=
  { g with promises := p_new :: g.promises }

/-- LAW I-a: Extending a PromiseGraph with any promise `p_new` that is either inadmissible
    under `canDepend` or not voluntarily observed (`observes`) leaves `evalPromise` for `p`
    bit-for-bit identical — for ANY body `B` and ANY assessment `V`! -/
theorem autonomy_unobserved_promise_inert {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (S : State P B) (p p_new : P)
    (hunobs : (canDepend g p p_new && g.observes p p_new) = false) :
    evalPromise (extendPromise g p_new) α S p = evalPromise g α S p := by
  have hdeps : deps (extendPromise g p_new) p = deps g p := by
    simp only [deps, extendPromise, canDepend, canObserve, inScope, inBoundary, bilateralBinding,
      List.filter_cons]
    simp only [canDepend, canObserve, inScope, inBoundary, bilateralBinding] at hunobs
    rw [hunobs]
    rfl
  unfold evalPromise
  rw [hdeps]
  rfl

/-- LAW I-b (Scope Autonomy): Any external promise `p_new` whose visibility `scope` excludes
    `promiser p` is unconditionally inert on `p`, even if `g.observes = fun _ _ => true`! -/
theorem autonomy_out_of_scope_inert {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (S : State P B) (p p_new : P)
    (hne : g.promiser p ≠ g.promiser p_new)
    (hout : g.scope p_new (g.promiser p) = false) :
    evalPromise (extendPromise g p_new) α S p = evalPromise g α S p := by
  apply autonomy_unobserved_promise_inert
  have hbeq : (g.promiser p == g.promiser p_new) = false := beq_false_of_ne hne
  simp [canDepend, canObserve, inScope, hbeq, hout]

/-- LAW I-c (TRUE NON-COERCION & CONDITIONAL PROMISE LAW):
    Adding ANY external promise `p_new` outside `promiser p`'s containment boundary that has
    the SAME polarity as `p` (e.g. an unsolicited `+` imposition vs any `+` promise of `promiser p`)
    is UNCONDITIONALLY INERT on `p` — even in full `scope`, even targeting `promiser p`, and
    even if `g.observes = fun _ _ => true`! An agent must explicitly issue a `-` acceptance
    promise targeting the donor before an external `+` offer can have any causal effect. -/
theorem autonomy_unaccepted_offer_inert {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (S : State P B) (p p_new : P)
    (hext : inBoundary g (g.promiser p) (g.promiser p_new) = false)
    (hpol : g.polarity p = g.polarity p_new) :
    evalPromise (extendPromise g p_new) α S p = evalPromise g α S p := by
  apply autonomy_unobserved_promise_inert
  simp [canDepend, hext, bilateralBinding, hpol]

/-- LAW I-d (BILATERAL TARGET ENFORCEMENT):
    Adding ANY external promise `p_new` outside `promiser p`'s containment boundary where either
    `p_new` does not target `promiser p` (preventing a passive listener in `scope \ target` from
    hijacking a promise addressed to someone else) OR `p` does not target `promiser p_new`
    (preventing unsolicited impositions from coercing an agent that never targeted the donor)
    is UNCONDITIONALLY INERT on `p` — even in `scope` and even if `g.observes = fun _ _ => true`! -/
theorem autonomy_untargeted_imposition_inert {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (S : State P B) (p p_new : P)
    (hext : inBoundary g (g.promiser p) (g.promiser p_new) = false)
    (htgt : g.target p_new (g.promiser p) = false ∨ g.target p (g.promiser p_new) = false) :
    evalPromise (extendPromise g p_new) α S p = evalPromise g α S p := by
  apply autonomy_unobserved_promise_inert
  rcases htgt with h1 | h2
  · simp [canDepend, hext, bilateralBinding, h1]
  · simp [canDepend, hext, bilateralBinding, h2]

end Baugr
