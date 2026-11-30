/-
  Baugr.Conditional — Conditional Promise Law (`+b | c`) & Burgess Complete Information

  Derived directly from:
    - Burgess (2014), "Spacetimes with Semantics (I)" (arXiv:1411.5563 L2320–2332, L3062–3082)
    - Burgess (2015), "Spacetimes with Semantics (II)" (arXiv:1505.01716v1 Def. L475)
    - Burgess (2026), "Quantitative Promise Theory" (arXiv:2606.08552v1 L651–730)

  Key Purity Principle:
    - `C` is a completely open prerequisite type (ZERO hardcoded boolean/quorum AST!).
    - Matching a promise body `B` against a condition `C` is parameterized by the observer's
      or domain's own relation `satisfies : B → C → Prop`.
    - Captures exact Self-Quenching (`+b | c` with own `+c`), Assisted Quenching
      (`+b | c` with own `-c` bound to assistant's `+c`), Null-Potency, and Burgess Complete
      Information (`∀ t ∈ d.target, t ∈ support.scope`).
    - Proves formally that Assisted Quenching is an EMERGENT property under `compose`!
-/
import Baugr.Core
import Baugr.Compose
import Baugr.Binding

namespace Baugr

/-- Self-quenching (`arXiv:2606.08552v1` L689):
    promiser `d.source` satisfies its own condition `c` by issuing an unconditional `+c` promise
    itself (`A --(+b | c)--> B` together with `A --(+c)--> B`). -/
def SelfQuenched {A B C : Type} (satisfies : B → C → Prop)
    (ag : Agent A B C) (d : Directional A B C) (c : C) : Prop :=
  ∃ sup ∈ ag.dirs,
    sup.source = d.source ∧
    sup.kind = .offer ∧
    satisfies sup.body c

/-- Assisted quenching (`arXiv:1411.5563` L2320–2332, `2606.08552v1` L711–724):
    promiser `d.source` declares a voluntary acceptance `-c` (`use`) that forms a bilateral
    binding with an assistant's offer `+c` (`prov`) satisfying `c`! -/
def AssistedQuenched {A B C : Type} (satisfies : B → C → Prop)
    (compat : B → B → Prop)
    (ag : Agent A B C) (d : Directional A B C) (c : C) : Prop :=
  ∃ use ∈ ag.dirs, ∃ prov ∈ ag.dirs,
    use.source = d.source ∧
    OfferAcceptPair prov use ∧
    compat prov.body use.body ∧
    satisfies use.body c ∧
    satisfies prov.body c

/-- Conditional promise `d` is quenched in `ag` iff either it is unconditional (`cond = none`),
    or its prerequisite `c` is self-quenched or assisted-quenched. -/
def IsQuenched {A B C : Type} (satisfies : B → C → Prop) (compat : B → B → Prop)
    (ag : Agent A B C) (d : Directional A B C) : Prop :=
  match d.cond with
  | none   => True
  | some c => SelfQuenched satisfies ag d c ∨ AssistedQuenched satisfies compat ag d c

/-- Null-potency (`arXiv:2606.08552v1` L680–683): a conditional promise with `cond = some c`
    is null-potent when neither self-quenched nor assisted-quenched. -/
def IsNullPotent {A B C : Type} (satisfies : B → C → Prop) (compat : B → B → Prop)
    (ag : Agent A B C) (d : Directional A B C) : Prop :=
  ¬IsQuenched satisfies compat ag d

/-- Conditional completeness of an agent/system: every promise in `ag` is quenched. -/
def AllQuenched {A B C : Type} (satisfies : B → C → Prop) (compat : B → B → Prop)
    (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, d.isPromise → IsQuenched satisfies compat ag d

/-- Burgess Complete Information (`arXiv:1505.01716v1` Def. L475, `2606.08552v1` L668–674):
    whenever `d` is a conditional promise (`+b | c`), every target `t ∈ d.target` can observe
    at least one supporting promise of `d.source` (`+c` or `-c`) that accounts for `c`
    (`t ∈ sup.scope`)! -/
def HasCompleteInfoFor {A B C : Type} (satisfies : B → C → Prop)
    (ag : Agent A B C) (d : Directional A B C) : Prop :=
  match d.cond with
  | none   => True
  | some c =>
    ∀ t ∈ d.target,
      ∃ sup ∈ ag.dirs,
        sup.source = d.source ∧
        sup.isPromise ∧
        satisfies sup.body c ∧
        t ∈ sup.scope

/-- Whole-agent Complete Information: every conditional promise in `ag` exposes its
    supporting prerequisite promise to all of its targets. -/
def CompleteInfo {A B C : Type} (satisfies : B → C → Prop) (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, d.isPromise → HasCompleteInfoFor satisfies ag d

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) (d : Directional A B C) (c : C) :
    Decidable (SelfQuenched satisfies ag d c) := by
  unfold SelfQuenched
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) (d : Directional A B C) (c : C) :
    Decidable (AssistedQuenched satisfies compat ag d c) := by
  unfold AssistedQuenched
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) (d : Directional A B C) :
    Decidable (IsQuenched satisfies compat ag d) := by
  unfold IsQuenched
  cases d.cond <;> infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) :
    Decidable (AllQuenched satisfies compat ag) := by
  unfold AllQuenched
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) (d : Directional A B C) :
    Decidable (HasCompleteInfoFor satisfies ag d) := by
  unfold HasCompleteInfoFor
  cases d.cond <;> infer_instance

instance {A B C : Type} [DecidableEq A]
    (satisfies : B → C → Prop) [∀ b c, Decidable (satisfies b c)]
    (ag : Agent A B C) :
    Decidable (CompleteInfo satisfies ag) := by
  unfold CompleteInfo
  infer_instance

-- ============================================================================
-- Universal Theorems on Conditional Promises & Complete Information
-- ============================================================================

/-- Unconditional promises are always quenched and trivially satisfy Complete Information. -/
theorem unconditional_isQuenched {A B C : Type} (satisfies : B → C → Prop)
    (compat : B → B → Prop) (ag : Agent A B C) {d : Directional A B C}
    (h : d.cond = none) : IsQuenched satisfies compat ag d := by
  simp [IsQuenched, h]

theorem unconditional_completeInfo {A B C : Type} (satisfies : B → C → Prop)
    (ag : Agent A B C) {d : Directional A B C}
    (h : d.cond = none) : HasCompleteInfoFor satisfies ag d := by
  simp [HasCompleteInfoFor, h]

/-- Null-potency of an isolated conditional promise (`arXiv:2606.08552v1` L680):
    if an agent declares ONLY `A --(+b | c)--> B` (where `b` does not itself satisfy `c`),
    then `d` is strictly null-potent (unquenched)! -/
theorem solo_conditional_nullPotent {A B C : Type}
    {satisfies : B → C → Prop} {compat : B → B → Prop}
    {a : A} {d : Directional A B C} {c : C}
    (hcond : d.cond = some c) (hnoself : ¬satisfies d.body c) :
    IsNullPotent satisfies compat (Agent.atomic a [d]) d := by
  unfold IsNullPotent IsQuenched
  rw [hcond]
  rintro (⟨sup, hsup, _, _, hsat⟩ | ⟨use, huse, _, _, _, _, _, hsat, _⟩)
  · simp only [Agent.atomic, List.mem_singleton] at hsup
    subst hsup
    exact hnoself hsat
  · simp only [Agent.atomic, List.mem_singleton] at huse
    subst huse
    exact hnoself hsat

/-- Monotonicity of quenching under binary composition: once a promise is quenched in `x`,
    composing `x` with any `y` preserves quenching! -/
theorem isQuenched_compose_left {A B C : Type} {satisfies : B → C → Prop}
    {compat : B → B → Prop} {x y : Agent A B C} {d : Directional A B C}
    (h : IsQuenched satisfies compat x d) :
    IsQuenched satisfies compat (Agent.compose x y) d := by
  unfold IsQuenched at h ⊢
  cases hc : d.cond with
  | none => trivial
  | some c =>
    rw [hc] at h
    rcases h with ⟨sup, hsup, hsrc, hk, hsat⟩ | ⟨use, huse, prov, hprov, hsrc, hoa, hcm, hsu, hsp⟩
    · exact Or.inl ⟨sup, List.mem_append_left _ hsup, hsrc, hk, hsat⟩
    · exact Or.inr ⟨use, List.mem_append_left _ huse, prov, List.mem_append_left _ hprov,
                    hsrc, hoa, hcm, hsu, hsp⟩

theorem isQuenched_compose_right {A B C : Type} {satisfies : B → C → Prop}
    {compat : B → B → Prop} {x y : Agent A B C} {d : Directional A B C}
    (h : IsQuenched satisfies compat y d) :
    IsQuenched satisfies compat (Agent.compose x y) d := by
  unfold IsQuenched at h ⊢
  cases hc : d.cond with
  | none => trivial
  | some c =>
    rw [hc] at h
    rcases h with ⟨sup, hsup, hsrc, hk, hsat⟩ | ⟨use, huse, prov, hprov, hsrc, hoa, hcm, hsu, hsp⟩
    · exact Or.inl ⟨sup, List.mem_append_right _ hsup, hsrc, hk, hsat⟩
    · exact Or.inr ⟨use, List.mem_append_right _ huse, prov, List.mem_append_right _ hprov,
                    hsrc, hoa, hcm, hsu, hsp⟩

/-- Compositional lifting of `AllQuenched` under binary `compose`. -/
theorem compose_allQuenched {A B C : Type} {satisfies : B → C → Prop}
    {compat : B → B → Prop} {x y : Agent A B C}
    (hx : AllQuenched satisfies compat x) (hy : AllQuenched satisfies compat y) :
    AllQuenched satisfies compat (Agent.compose x y) := by
  intro d hd hp
  rcases List.mem_append.mp hd with hdx | hdy
  · exact isQuenched_compose_left (hx d hdx hp)
  · exact isQuenched_compose_right (hy d hdy hp)

/-- Compositional lifting of Burgess Complete Information under binary `compose`. -/
theorem compose_completeInfo {A B C : Type} {satisfies : B → C → Prop}
    {x y : Agent A B C}
    (hx : CompleteInfo satisfies x) (hy : CompleteInfo satisfies y) :
    CompleteInfo satisfies (Agent.compose x y) := by
  intro d hd hp
  unfold HasCompleteInfoFor
  cases hc : d.cond with
  | none => trivial
  | some c =>
    intro t ht
    rcases List.mem_append.mp hd with hdx | hdy
    · have hci := hx d hdx hp
      unfold HasCompleteInfoFor at hci
      rw [hc] at hci
      rcases hci t ht with ⟨sup, hsup, hsrc, hsp, hsat, hts⟩
      exact ⟨sup, List.mem_append_left _ hsup, hsrc, hsp, hsat, hts⟩
    · have hci := hy d hdy hp
      unfold HasCompleteInfoFor at hci
      rw [hc] at hci
      rcases hci t ht with ⟨sup, hsup, hsrc, hsp, hsat, hts⟩
      exact ⟨sup, List.mem_append_right _ hsup, hsrc, hsp, hsat, hts⟩

/-- **Emergence Theorem for Assisted Conditional Quenching**:
    There exist two agents `dispenser` (holding `+coffee | credit` and `-credit`) and
    `coinBox` (holding `+credit`) such that `dispenser`'s conditional promise is NOT quenched
    in `dispenser` alone, yet BECOMES quenched in `Agent.compose coinBox dispenser`! -/
theorem assisted_quenching_is_emergent :
    ∃ (coinBox dispenser : Agent Nat Nat Nat) (dCoffee : Directional Nat Nat Nat),
      dCoffee ∈ dispenser.dirs ∧
      IsNullPotent (fun b c => b = c) (fun b₁ b₂ => b₁ = b₂) dispenser dCoffee ∧
      IsQuenched (fun b c => b = c) (fun b₁ b₂ => b₁ = b₂) (Agent.compose coinBox dispenser) dCoffee := by
  -- Body 0 = credit, Body 1 = coffee; Agent 0 = coinBox, Agent 1 = dispenser, Agent 2 = buyer
  let dCreditOffer : Directional Nat Nat Nat :=
    { source := 0, kind := .offer, body := 0, cond := none, target := [1], scope := [0, 1] }
  let dCreditAccept : Directional Nat Nat Nat :=
    { source := 1, kind := .accept, body := 0, cond := none, target := [0], scope := [1, 0, 2] }
  let dCoffee : Directional Nat Nat Nat :=
    { source := 1, kind := .offer, body := 1, cond := some 0, target := [2], scope := [1, 2] }
  let coinBox := Agent.atomic 0 [dCreditOffer]
  let dispenser := Agent.atomic 1 [dCreditAccept, dCoffee]
  refine ⟨coinBox, dispenser, dCoffee, by simp [dispenser, Agent.atomic], ?_, ?_⟩
  · -- Null-potent in `dispenser` alone (no `+credit` offer exists in `dispenser`!)
    unfold IsNullPotent IsQuenched
    rintro (⟨sup, hsup, _, hk, hsat⟩ | ⟨use, huse, prov, hprov, _, hoa, _, _, hsatp⟩)
    · simp only [dispenser, Agent.atomic, List.mem_cons, List.not_mem_nil, or_false] at hsup
      rcases hsup with rfl | rfl
      · cases hk
      · cases hsat
    · simp only [dispenser, Agent.atomic, List.mem_cons, List.not_mem_nil, or_false] at hprov
      rcases hprov with rfl | rfl
      · exact absurd hoa.1 (by decide)
      · cases hsatp
  · -- Assisted-quenched in `compose coinBox dispenser`!
    unfold IsQuenched
    refine Or.inr ⟨dCreditAccept, by simp [Agent.compose, dispenser, Agent.atomic],
                   dCreditOffer, by simp [Agent.compose, coinBox, Agent.atomic],
                   rfl, ?_, rfl, rfl, rfl⟩
    simp [OfferAcceptPair, dCreditOffer, dCreditAccept]

end Baugr
