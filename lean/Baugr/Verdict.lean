/-
  Baugr.Verdict — Three-Valued Proof Outcomes & Formal Independence

  A formal check of a proposition `P` does not merely assert truth:
  it yields one of three lossless logical outcomes:
    - `holds (pf : P)`           — mechanically proved true
    - `violated (ref : ¬P)`      — mechanically proved false (with refutation)
    - `undetermined`             — neither proved nor refuted from available hypotheses

  For properties genuinely independent of a hypothesis class `H`, `Independent H P`
  provides a constructive two-model witness (one satisfying `H ∧ P`, one satisfying `H ∧ ¬P`).
-/

namespace Baugr

/-- Lossless three-valued proof outcome for an arbitrary proposition `P`. -/
inductive Verdict (P : Prop) where
  | holds        (proof : P)
  | violated     (refutation : ¬P)
  | undetermined

namespace Verdict

/-- Converts any decidable proposition into an exact `holds` or `violated` verdict. -/
def ofDecidable (P : Prop) [Decidable P] : Verdict P :=
  if h : P then .holds h else .violated h

/-- Extracts a boolean decision if the verdict is determined (`none` when `undetermined`). -/
def toOption {P : Prop} : Verdict P → Option Bool
  | .holds _      => some true
  | .violated _   => some false
  | .undetermined => none

/-- True iff the proposition was mechanically proved to hold. -/
def isHolds {P : Prop} : Verdict P → Bool
  | .holds _ => true
  | _        => false

/-- True iff the proposition was mechanically refuted. -/
def isViolated {P : Prop} : Verdict P → Bool
  | .violated _ => true
  | _           => false

/-- True iff the proposition remained undetermined. -/
def isUndetermined {P : Prop} : Verdict P → Bool
  | .undetermined => true
  | _             => false

/-- Monotonic implication map on verdicts (preserves `holds` along `P → Q`;
    contrapositively lifts `violated` only when the converse `Q → P` holds). -/
def mapIff {P Q : Prop} (h : P ↔ Q) : Verdict P → Verdict Q
  | .holds hp     => .holds (h.mp hp)
  | .violated hnp => .violated (fun hq => hnp (h.mpr hq))
  | .undetermined => .undetermined

/-- Weakens a verdict along a one-way implication `P → Q`:
    `holds P` becomes `holds Q`, while `violated P` becomes `undetermined` (cannot refute `Q`). -/
def weaken {P Q : Prop} (h : P → Q) : Verdict P → Verdict Q
  | .holds hp => .holds (h hp)
  | _         => .undetermined

/-- Conjunction of two verdicts:
    - `holds` iff both hold;
    - `violated` if either is refuted;
    - `undetermined` otherwise. -/
def and {P Q : Prop} : Verdict P → Verdict Q → Verdict (P ∧ Q)
  | .holds hp,     .holds hq     => .holds ⟨hp, hq⟩
  | .violated hnp, _             => .violated (fun h => hnp h.1)
  | _,             .violated hnq => .violated (fun h => hnq h.2)
  | _,             _             => .undetermined

/-- Disjunction of two verdicts:
    - `holds` if either holds;
    - `violated` iff both are refuted;
    - `undetermined` otherwise. -/
def or {P Q : Prop} : Verdict P → Verdict Q → Verdict (P ∨ Q)
  | .holds hp,     _             => .holds (.inl hp)
  | _,             .holds hq     => .holds (.inr hq)
  | .violated hnp, .violated hnq => .violated (fun h => h.elim hnp hnq)
  | _,             _             => .undetermined

/-- Logical negation flips `holds` and `violated`, preserving `undetermined`. -/
def not {P : Prop} : Verdict P → Verdict (¬P)
  | .holds hp     => .violated (fun hnp => hnp hp)
  | .violated hnp => .holds hnp
  | .undetermined => .undetermined

/-- Conditional lift: given a proof that `P → Q → R`, lifts two `holds` verdicts to `holds R`,
    otherwise stays `undetermined` (honest when `P ∧ Q` is sufficient but not necessary for `R`). -/
def lift2 {P Q R : Prop} (f : P → Q → R) : Verdict P → Verdict Q → Verdict R
  | .holds hp, .holds hq => .holds (f hp hq)
  | _,         _         => .undetermined

theorem and_holds_iff {P Q : Prop} (vp : Verdict P) (vq : Verdict Q) :
    (vp.and vq).isHolds = true ↔ vp.isHolds = true ∧ vq.isHolds = true := by
  cases vp <;> cases vq <;> simp [Verdict.and, Verdict.isHolds]

theorem not_isHolds_iff_isViolated {P : Prop} (v : Verdict P) :
    v.not.isHolds = true ↔ v.isViolated = true := by
  cases v <;> simp [Verdict.not, Verdict.isHolds, Verdict.isViolated]

end Verdict

/-- Constructive proof that predicate `P` is formally independent of hypotheses `H`
    over a model universe `U`: there exist two models satisfying `H`, one where `P` holds
    and one where `¬P` holds. Therefore no sound deduction from `H` alone can decide `P`. -/
def Independent {U : Type u} (H P : U → Prop) : Prop :=
  (∃ u, H u ∧ P u) ∧ (∃ u, H u ∧ ¬P u)

/-- Soundness consequence of `Independent`: `H` implies neither `P` nor `¬P`. -/
theorem Independent.not_entails {U : Type u} {H P : U → Prop}
    (hind : Independent H P) : ¬(∀ u, H u → P u) ∧ ¬(∀ u, H u → ¬P u) := by
  rcases hind with ⟨⟨uPos, hPosH, hPosP⟩, ⟨uNeg, hNegH, hNegNP⟩⟩
  exact ⟨fun hall => hNegNP (hall uNeg hNegH),
         fun hnone => hnone uPos hPosH hPosP⟩

end Baugr
