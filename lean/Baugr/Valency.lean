/-
  Baugr.Valency — Promise Valency, Exclusivity & Over-Commitment (`arXiv:1505.01716v1` §2.7)

  Derived directly from Burgess (2015), "Spacetimes with Semantics (II)" (L565–643, L3008):
    - Measures how many bilateral partners bind to a given offer (`+b#n`) or acceptance (`-b#n`).
    - Fermionic / exclusive binding = valency `1`; bounded slot sharing = valency `n`;
      bosonic / broadcast = unbounded.
    - Parametric over observer-local `compat : B → B → Bool` (zero hardcoded resource algebra!).
-/
import Baugr.Core
import Baugr.Compose
import Baugr.Binding

namespace Baugr

/-- All complementary compatible partners of directional `d` within `ag`. -/
def partnersOf {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (ag : Agent A B C) (d : Directional A B C) : List (Directional A B C) :=
  ag.dirs.filter (fun other => decide (ComplementaryPair d other) && compat d.body other.body)

/-- Binding degree (realized valence) of directional `d` within `ag`. -/
def bindingDegree {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (ag : Agent A B C) (d : Directional A B C) : Nat :=
  (partnersOf compat ag d).length

/-- Directional `d` respects capacity bound `cap` (`+b#cap`, not over-committed). -/
def WithinValency {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (cap : Nat) (ag : Agent A B C) (d : Directional A B C) : Prop :=
  bindingDegree compat ag d ≤ cap

/-- Exclusive (fermionic, `#1`) binding: at most one bilateral partner binds to `d`. -/
def IsExclusive {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (ag : Agent A B C) (d : Directional A B C) : Prop :=
  WithinValency compat 1 ag d

/-- Saturated directional (`arXiv:1505.01716v1` Def. L596): degree has reached capacity `cap`. -/
def IsSaturated {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (cap : Nat) (ag : Agent A B C) (d : Directional A B C) : Prop :=
  cap ≤ bindingDegree compat ag d

/-- Over-committed directional (`arXiv:1505.01716v1` Def. L578): degree strictly exceeds `cap`. -/
def IsOverCommitted {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (cap : Nat) (ag : Agent A B C) (d : Directional A B C) : Prop :=
  cap < bindingDegree compat ag d

instance {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (cap : Nat) (ag : Agent A B C) (d : Directional A B C) :
    Decidable (WithinValency compat cap ag d) :=
  inferInstanceAs (Decidable (bindingDegree compat ag d ≤ cap))

instance {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (ag : Agent A B C) (d : Directional A B C) :
    Decidable (IsExclusive compat ag d) :=
  inferInstanceAs (Decidable (WithinValency compat 1 ag d))

instance {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (cap : Nat) (ag : Agent A B C) (d : Directional A B C) :
    Decidable (IsSaturated compat cap ag d) :=
  inferInstanceAs (Decidable (cap ≤ bindingDegree compat ag d))

instance {A B C : Type} [DecidableEq A] (compat : B → B → Bool)
    (cap : Nat) (ag : Agent A B C) (d : Directional A B C) :
    Decidable (IsOverCommitted compat cap ag d) :=
  inferInstanceAs (Decidable (cap < bindingDegree compat ag d))

/-- Impositions always have binding degree `0` (cannot accumulate promise bindings). -/
theorem imposition_bindingDegree_zero {A B C : Type} [DecidableEq A]
    (compat : B → B → Bool) (ag : Agent A B C) {d : Directional A B C}
    (h : d.isImposition) :
    bindingDegree compat ag d = 0 := by
  unfold bindingDegree partnersOf
  suffices hf : ag.dirs.filter (fun other => decide (ComplementaryPair d other) && compat d.body other.body) = [] by
    rw [hf]; rfl
  induction ag.dirs with
  | nil => rfl
  | cons x rest ih =>
    have hno : ¬ComplementaryPair d x := imposition_never_binds_left h
    simp [List.filter, hno, ih]

/-- Additivity of binding degree under binary agent composition (`compose x y`). -/
theorem bindingDegree_compose {A B C : Type} [DecidableEq A]
    (compat : B → B → Bool) (x y : Agent A B C) (d : Directional A B C) :
    bindingDegree compat (Agent.compose x y) d =
      bindingDegree compat x d + bindingDegree compat y d := by
  simp [bindingDegree, partnersOf, Agent.compose, List.filter_append, List.length_append]

/-- Compositional valency bound: if `d` uses at most `c₁` slots in `x` and `c₂` slots in `y`,
    then `d` uses at most `c₁ + c₂` slots in `compose x y`. -/
theorem withinValency_compose {A B C : Type} [DecidableEq A]
    {compat : B → B → Bool} {c₁ c₂ : Nat} {x y : Agent A B C} {d : Directional A B C}
    (hx : WithinValency compat c₁ x d) (hy : WithinValency compat c₂ y d) :
    WithinValency compat (c₁ + c₂) (Agent.compose x y) d := by
  unfold WithinValency at hx hy ⊢
  rw [bindingDegree_compose]
  exact Nat.add_le_add hx hy

/-- Saturation is upward-closed under composition (once saturated in `x`, stays saturated in `compose x y`). -/
theorem isSaturated_compose_left {A B C : Type} [DecidableEq A]
    {compat : B → B → Bool} {cap : Nat} {x y : Agent A B C} {d : Directional A B C}
    (hx : IsSaturated compat cap x d) :
    IsSaturated compat cap (Agent.compose x y) d := by
  unfold IsSaturated at hx ⊢
  rw [bindingDegree_compose]
  exact Nat.le_trans hx (Nat.le_add_right _ _)

/-- Over-commitment is strictly the negation of `WithinValency`. -/
theorem isOverCommitted_iff_not_withinValency {A B C : Type} [DecidableEq A]
    (compat : B → B → Bool) (cap : Nat) (ag : Agent A B C) (d : Directional A B C) :
    IsOverCommitted compat cap ag d ↔ ¬WithinValency compat cap ag d := by
  unfold IsOverCommitted WithinValency
  omega

end Baugr
