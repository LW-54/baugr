/-
  Baugr.Binding — Symmetric Bilateral Promise Bindings & Observer-Relative Visibility

  Derived directly from:
    - Burgess (2014), "Spacetimes with Semantics (I)" (arXiv:1411.5563 L2260–2318)
    - Burgess (2015), "Spacetimes with Semantics (II)" (arXiv:1505.01716v1 L773–804)
    - Burgess (2026), "Quantitative Promise Theory" (arXiv:2606.08552v1 L601–620)

  Key Purity Principle:
    - There is NO global hardcoded `overlap(b₁, b₂)` function in the theory!
    - Structural binding requires ONLY opposite promise polarities (`+` meets `-`),
      mutual targeting, and mutual visibility in scope.
    - Any observer `obs ∈ σ₁ ∩ σ₂` perceives BOTH fragments and applies its OWN
      local body-compatibility interpretation `compat : B → B → Prop` (or `Bool`).
    - Proves formally that bindings are an EMERGENT property under binary `compose`:
      neither atomic agent has a binding alone, yet `compose x y` does!
-/
import Baugr.Core
import Baugr.Compose

namespace Baugr

/-- Structural complementary promise pair (`arXiv:1411.5563` L2260–2276):
    `d₁` and `d₂` form a symmetric bilateral promise channel iff:
    1. Opposite promise polarities (`+` meets `-`; impositions `!` NEVER bind!),
    2. Mutual targeting (`d₂.source ∈ d₁.target ∧ d₁.source ∈ d₂.target`),
    3. Mutual scope visibility (`d₂.source ∈ d₁.scope ∧ d₁.source ∈ d₂.scope`). -/
def ComplementaryPair {A B C : Type} (d₁ d₂ : Directional A B C) : Prop :=
  d₁.kind.isOppositePromise d₂.kind = true ∧
  d₂.source ∈ d₁.target ∧
  d₁.source ∈ d₂.target ∧
  d₂.source ∈ d₁.scope ∧
  d₁.source ∈ d₂.scope

/-- Ordered offer-acceptance binding pair (`d_offer` is `+`, `d_accept` is `-`). -/
def OfferAcceptPair {A B C : Type} (dOffer dAccept : Directional A B C) : Prop :=
  dOffer.kind = .offer ∧
  dAccept.kind = .accept ∧
  dAccept.source ∈ dOffer.target ∧
  dOffer.source ∈ dAccept.target ∧
  dAccept.source ∈ dOffer.scope ∧
  dOffer.source ∈ dAccept.scope

/-- Observer-relative binding perception (`arXiv:1411.5563` L2306–2317):
    observer `obs` perceives a cooperative binding between `d₁` and `d₂` under its OWN
    local body-compatibility relation `compat` iff `d₁, d₂` form a complementary pair,
    `obs ∈ σ₁ ∩ σ₂` (sees both fragments), and `compat d₁.body d₂.body` holds locally for `obs`. -/
def ObserverPerceivesBinding {A B C : Type}
    (compat : B → B → Prop) (obs : A) (d₁ d₂ : Directional A B C) : Prop :=
  ComplementaryPair d₁ d₂ ∧
  obs ∈ d₁.scope ∧
  obs ∈ d₂.scope ∧
  compat d₁.body d₂.body

/-- An agent (or composed superagent) exhibits an internal/visible bilateral binding
    under observer-local compatibility `compat`. -/
def HasBinding {A B C : Type} (compat : B → B → Prop) (ag : Agent A B C) : Prop :=
  ∃ d₁ ∈ ag.dirs, ∃ d₂ ∈ ag.dirs, ComplementaryPair d₁ d₂ ∧ compat d₁.body d₂.body

instance {A B C : Type} [DecidableEq A] (d₁ d₂ : Directional A B C) :
    Decidable (ComplementaryPair d₁ d₂) := by
  unfold ComplementaryPair
  infer_instance

instance {A B C : Type} [DecidableEq A] (d₁ d₂ : Directional A B C) :
    Decidable (OfferAcceptPair d₁ d₂) := by
  unfold OfferAcceptPair
  infer_instance

instance {A B C : Type} [DecidableEq A]
    (compat : B → B → Prop) [∀ b₁ b₂, Decidable (compat b₁ b₂)]
    (ag : Agent A B C) : Decidable (HasBinding compat ag) := by
  unfold HasBinding
  infer_instance

-- ============================================================================
-- Universal Laws of Bilateral Binding
-- ============================================================================

/-- Symmetry of complementary promise pairs (`ComplementaryPair d₁ d₂ ↔ ComplementaryPair d₂ d₁`). -/
theorem complementaryPair_symm {A B C : Type} {d₁ d₂ : Directional A B C}
    (h : ComplementaryPair d₁ d₂) : ComplementaryPair d₂ d₁ := by
  rcases h with ⟨hpol, ht1, ht2, hs1, hs2⟩
  rw [DirKind.isOppositePromise_symm] at hpol
  exact ⟨hpol, ht2, ht1, hs2, hs1⟩

/-- Irreflexivity: no promise can form a complementary pair with itself. -/
theorem complementaryPair_irrefl {A B C : Type} (d : Directional A B C) :
    ¬ComplementaryPair d d := by
  rintro ⟨hpol, _⟩
  rw [DirKind.isOppositePromise_irrefl] at hpol
  cases hpol

/-- Same-polarity non-binding: two offers (`+`/`+`) or two acceptances (`-`/`-`) never bind! -/
theorem same_polarity_no_binding {A B C : Type} {d₁ d₂ : Directional A B C}
    (h : d₁.kind = d₂.kind) : ¬ComplementaryPair d₁ d₂ := by
  rintro ⟨hpol, _⟩
  rw [h, DirKind.isOppositePromise_irrefl] at hpol
  cases hpol

/-- Imposition non-binding (`arXiv:1401.3381v1` §1.2):
    an imposition (`!`) NEVER forms a bilateral promise binding with any directional! -/
theorem imposition_never_binds_left {A B C : Type} {d₁ d₂ : Directional A B C}
    (h : d₁.isImposition) : ¬ComplementaryPair d₁ d₂ := by
  rintro ⟨hpol, _⟩
  rw [h, DirKind.isOppositePromise_impose_left] at hpol
  cases hpol

theorem imposition_never_binds_right {A B C : Type} {d₁ d₂ : Directional A B C}
    (h : d₂.isImposition) : ¬ComplementaryPair d₁ d₂ := by
  rintro ⟨hpol, _⟩
  rw [h, DirKind.isOppositePromise_impose_right] at hpol
  cases hpol

/-- Untargeted / passive-listener non-binding (`scope \ target` hijack prevention):
    even if `d₂.source ∈ d₁.scope`, if `d₂.source ∉ d₁.target`, no binding forms! -/
theorem untargeted_no_binding {A B C : Type} {d₁ d₂ : Directional A B C}
    (h : d₂.source ∉ d₁.target) : ¬ComplementaryPair d₁ d₂ := by
  rintro ⟨_, ht1, _⟩
  exact h ht1

/-- Surprise-promise non-binding (`arXiv:0810.3294v5` L722–727):
    even if `d₁` targets `d₂.source`, if `d₂.source ∉ d₁.scope`, no binding forms! -/
theorem out_of_scope_no_binding {A B C : Type} {d₁ d₂ : Directional A B C}
    (h : d₂.source ∉ d₁.scope) : ¬ComplementaryPair d₁ d₂ := by
  rintro ⟨_, _, _, hs1, _⟩
  exact h hs1

/-- Observer-relative visibility characterization (`arXiv:1411.5563` L2306–2317):
    an observer `obs` perceiving a binding between `d₁` and `d₂` in `ag` strictly sees
    both `d₁` and `d₂` inside its local `viewOf obs`! -/
theorem observerPerceivesBinding_in_view {A B C : Type} [DecidableEq A]
    {compat : B → B → Prop} {obs : A} {ag : Agent A B C} {d₁ d₂ : Directional A B C}
    (hd₁ : d₁ ∈ ag.dirs) (hd₂ : d₂ ∈ ag.dirs)
    (hp : ObserverPerceivesBinding compat obs d₁ d₂) :
    d₁ ∈ ag.viewOf obs ∧ d₂ ∈ ag.viewOf obs :=
  ⟨mem_fragmentsFor.mpr ⟨hd₁, hp.2.1⟩, mem_fragmentsFor.mpr ⟨hd₂, hp.2.2.1⟩⟩

/-- `OfferAcceptPair` implies `ComplementaryPair`. -/
theorem offerAcceptPair_is_complementary {A B C : Type} {dO dA : Directional A B C}
    (h : OfferAcceptPair dO dA) : ComplementaryPair dO dA := by
  rcases h with ⟨ho, ha, ht1, ht2, hs1, hs2⟩
  exact ⟨by simp [ho, ha, DirKind.isOppositePromise], ht1, ht2, hs1, hs2⟩

/-- Functoriality: `mapId f` preserves every complementary pair! -/
theorem mapId_preserves_complementaryPair {A₁ A₂ B C : Type} (f : A₁ → A₂)
    {d₁ d₂ : Directional A₁ B C} (h : ComplementaryPair d₁ d₂) :
    ComplementaryPair (d₁.mapId f) (d₂.mapId f) := by
  rcases h with ⟨hpol, ht1, ht2, hs1, hs2⟩
  exact ⟨hpol,
    List.mem_map_of_mem ht1, List.mem_map_of_mem ht2,
    List.mem_map_of_mem hs1, List.mem_map_of_mem hs2⟩

/-- Monotonicity under binary composition: bindings in `x` or `y` persist in `compose x y`. -/
theorem hasBinding_compose_left {A B C : Type} {compat : B → B → Prop}
    {x y : Agent A B C} (h : HasBinding compat x) :
    HasBinding compat (Agent.compose x y) := by
  rcases h with ⟨d₁, h1, d₂, h2, hcp, hcm⟩
  exact ⟨d₁, List.mem_append_left _ h1, d₂, List.mem_append_left _ h2, hcp, hcm⟩

theorem hasBinding_compose_right {A B C : Type} {compat : B → B → Prop}
    {x y : Agent A B C} (h : HasBinding compat y) :
    HasBinding compat (Agent.compose x y) := by
  rcases h with ⟨d₁, h1, d₂, h2, hcp, hcm⟩
  exact ⟨d₁, List.mem_append_right _ h1, d₂, List.mem_append_right _ h2, hcp, hcm⟩

/-- **Emergence Theorem for Bilateral Bindings**:
    There exist two autonomous agents `x` and `y` such that NEITHER `x` nor `y` has any
    binding on its own, yet `Agent.compose x y` DOES exhibit a bilateral binding!
    Proves formally that bindings are a genuinely emergent collective property. -/
theorem binding_is_emergent :
    ∃ (x y : Agent Nat Unit Unit),
      ¬HasBinding (fun _ _ => True) x ∧
      ¬HasBinding (fun _ _ => True) y ∧
      HasBinding (fun _ _ => True) (Agent.compose x y) := by
  let dOffer : Directional Nat Unit Unit :=
    { source := 0, kind := .offer, body := (), cond := none, target := [1], scope := [0, 1] }
  let dAccept : Directional Nat Unit Unit :=
    { source := 1, kind := .accept, body := (), cond := none, target := [0], scope := [1, 0] }
  let x := Agent.atomic 0 [dOffer]
  let y := Agent.atomic 1 [dAccept]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rintro ⟨d₁, h1, d₂, h2, hcp, _⟩
    simp only [x, Agent.atomic, List.mem_singleton] at h1 h2
    subst h1; subst h2
    exact complementaryPair_irrefl dOffer hcp
  · rintro ⟨d₁, h1, d₂, h2, hcp, _⟩
    simp only [y, Agent.atomic, List.mem_singleton] at h1 h2
    subst h1; subst h2
    exact complementaryPair_irrefl dAccept hcp
  · refine ⟨dOffer, by simp [Agent.compose, x, Agent.atomic],
            dAccept, by simp [Agent.compose, y, Agent.atomic], ?_, trivial⟩
    simp [ComplementaryPair, dOffer, dAccept, DirKind.isOppositePromise]

end Baugr
