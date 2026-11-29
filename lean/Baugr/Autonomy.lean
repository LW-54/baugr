/-
  Baugr.Autonomy — Axiom of Autonomy, Scope Locality, Non-Coercion & Covert-Channel Independence

  Derived from:
    - Bergstra & Burgess (2008), "A Static Theory of Promises" (arXiv:0810.3294v5)
    - Bergstra & Burgess (2014), "Promises, Impositions, and other Directionals" (arXiv:1401.3381v1)

  Proves:
    1. Scope Locality of Fragmentation: adding any directional with `obs ∉ d.scope` leaves
       `fragmentsFor obs` bit-for-bit invariant.
    2. Black-Box Non-Coercion: any opaque autonomous agent transition `f : S → List Directional → S × Out`
       operating solely on its local fragment view is unconditionally invariant under arbitrary
       out-of-scope promises and impositions!
    3. Covert-Channel Honesty (`Independent`): proves constructively that absence of hidden
       out-of-band side channels (e.g., shared OS filesystem) CANNOT be deduced from observable
       directional declarations alone — justifying `Verdict.undetermined` whenever no isolation
       hypothesis is supplied!
-/
import Baugr.Core
import Baugr.Compose
import Baugr.Verdict

namespace Baugr

/-- Adding a directional whose scope excludes `obs` leaves `obs`'s fragment view unchanged. -/
theorem fragmentsFor_cons_out_of_scope {A B C : Type} [DecidableEq A]
    {obs : A} {d : Directional A B C} {dirs : List (Directional A B C)}
    (hnot : obs ∉ d.scope) :
    fragmentsFor obs (d :: dirs) = fragmentsFor obs dirs := by
  simp [fragmentsFor, hnot]

/-- Composing an agent `x` with an external agent `ext` whose directionals all exclude `obs`
    from their scopes leaves `obs`'s local view bit-for-bit identical. -/
theorem viewOf_compose_out_of_scope {A B C : Type} [DecidableEq A]
    {obs : A} {x ext : Agent A B C}
    (hout : ∀ d ∈ ext.dirs, obs ∉ d.scope) :
    (Agent.compose x ext).viewOf obs = x.viewOf obs := by
  rw [Agent.viewOf_compose]
  suffices h : ext.viewOf obs = [] by rw [h, List.append_nil]
  cases ext with
  | mk ms ds =>
    unfold Agent.viewOf fragmentsFor
    dsimp only at hout ⊢
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      have hd : obs ∉ d.scope := hout d (List.mem_cons_self ..)
      have hrest : ∀ d' ∈ rest, obs ∉ d'.scope :=
        fun d' hd' => hout d' (List.mem_cons_of_mem d hd')
      simp [List.filter, hd, ih hrest]

/-- Opaque black-box autonomous agent transition (`arXiv:1401.3381v1` L330–333):
    the agent owns private state `S` and reacts strictly to the directional fragments
    delivered in its scope (never seeing any other agent's internals or out-of-scope utterances). -/
abbrev BlackBoxStep (A B C S Out : Type) :=
  S → List (Directional A B C) → S × Out

/-- Universal Black-Box Non-Coercion Theorem:
    for ANY arbitrary private state `S`, ANY private assessment/decision function `step`,
    and ANY external agent `ext` whose directionals (promises OR impositions!) omit `obs`
    from their scope, `ext` has ZERO causal effect on `obs`'s next state or output! -/
theorem blackBox_nonCoercion_out_of_scope {A B C S Out : Type} [DecidableEq A]
    (obs : A) (step : BlackBoxStep A B C S Out) (st : S)
    {x ext : Agent A B C}
    (hout : ∀ d ∈ ext.dirs, obs ∉ d.scope) :
    step st ((Agent.compose x ext).viewOf obs) = step st (x.viewOf obs) := by
  rw [viewOf_compose_out_of_scope hout]

/-- Surprise-directional inertness (`arXiv:0810.3294v5` L722–727):
    even if `d` explicitly targets `obs`, if `obs ∉ d.scope` (a secret/surprise promise or
    unheard imposition), `d` does not enter `obs`'s fragment view and cannot coerce `obs`. -/
theorem surprise_directional_inert {A B C S Out : Type} [DecidableEq A]
    (obs : A) (step : BlackBoxStep A B C S Out) (st : S)
    (dirs : List (Directional A B C)) (d : Directional A B C)
    (_htarget : obs ∈ d.target) (hnot : obs ∉ d.scope) :
    step st (fragmentsFor obs (d :: dirs)) = step st (fragmentsFor obs dirs) := by
  rw [fragmentsFor_cons_out_of_scope hnot]

/-- A system execution coupled with an opaque environment channel `Env` models the honest
    reality that an implementation might or might not possess unmodeled covert channels
    (e.g., shared filesystem, raw sockets, global mutable state). -/
structure RealizedAgent (A B C : Type) where
  spec            : Agent A B C
  hasCovertAccess : Bool

/-- Observable Promise Theory adherence depends only on `spec`. -/
def ObservableAdheres {A B C : Type} (r : RealizedAgent A B C) : Prop :=
  r.spec.AllSelfScoped ∧ r.spec.NonImpersonating

/-- Strong physical isolation: no unmodeled covert side-channels outside declared directionals. -/
def NoCovertChannels {A B C : Type} (r : RealizedAgent A B C) : Prop :=
  r.hasCovertAccess = false

/-- Formal Honesty / Anti-False-Confidence Theorem:
    `NoCovertChannels` is formally INDEPENDENT of `ObservableAdheres`!
    Knowing only that an agent's observable promises adhere to Promise Theory proves
    neither that it has zero covert channels nor that it violates isolation — so any honest
    verifier without an external isolation hypothesis MUST return `Verdict.undetermined`! -/
theorem noCovertChannels_independent_of_observable :
    Independent
      (fun r : RealizedAgent Unit Unit Unit => ObservableAdheres r)
      (fun r : RealizedAgent Unit Unit Unit => NoCovertChannels r) := by
  constructor
  · exact ⟨{ spec := Agent.empty, hasCovertAccess := false },
           ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, rfl⟩
  · exact ⟨{ spec := Agent.empty, hasCovertAccess := true },
           ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, by simp [NoCovertChannels]⟩

end Baugr
