/-
  Baugr.Thm.Stratification — Single-Pass Acyclic Stratification, Fixed-Point Exactness,
  Order Independence (Law IV), and Causal DAG Acyclicity (Zero Closed Timelike Curves)
  over arbitrary payload `B` and arbitrary subjective assessment `V`!
-/
import Baugr.Thm.LightCone

namespace Baugr

/-- Executable `checkValidStratification` implies formal `ValidStratification`. -/
theorem checkValidStratification_sound {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (rank : P → Nat)
    (hchk : checkValidStratification g rank = true) :
    ValidStratification g rank := by
  intro p hp d hd
  simp only [checkValidStratification, List.all_eq_true] at hchk
  have h1 := hchk p hp d hd
  exact of_decide_eq_true h1

/-- Once stratum `s` reaches or passes `rank p`, `evalGraph` never alters `p` again. -/
theorem evalGraph_stable {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (rank : P → Nat)
    (p : P) : ∀ {s t : Nat}, rank p ≤ s → s ≤ t →
      evalGraph g α rank s p = evalGraph g α rank t p := by
  intro s t hps hst
  induction hst with
  | refl => rfl
  | @step m hm ih =>
    rw [ih]
    simp only [evalGraph]
    have hsm : s ≤ m := hm
    have hne : rank p ≠ m + 1 := by omega
    simp [hne]

/-- Promises strictly above stratum `s` have not been evaluated yet (`none`). -/
private theorem evalGraph_above_none {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V) (rank : P → Nat)
    (p : P) : ∀ {s : Nat}, s < rank p → evalGraph g α rank s p = none
  | 0, hlt => by
      simp only [evalGraph]
      have hne : rank p ≠ 0 := by omega
      simp [hne]
  | s + 1, hlt => by
      simp only [evalGraph]
      have hne : rank p ≠ s + 1 := by omega
      simp only [hne, and_false, ↓reduceIte]
      exact evalGraph_above_none g α rank p (by omega)

/-- Exact fixed-point property: for any valid stratification bounded by `maxS`,
    every `p ∈ g.promises` satisfies `F p = evalPromise g α F p`! -/
theorem evalGraph_fixed_point {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V)
    (rank : P → Nat) (maxS : Nat)
    (hvalid : ValidStratification g rank)
    (hbound : ∀ p ∈ g.promises, rank p ≤ maxS) :
    ∀ p ∈ g.promises,
      evalGraph g α rank maxS p = evalPromise g α (evalGraph g α rank maxS) p := by
  intro p hp
  have hle : rank p ≤ maxS := hbound p hp
  rw [← evalGraph_stable g α rank p (Nat.le_refl (rank p)) hle]
  cases hr : rank p with
  | zero =>
    simp only [evalGraph, hp, hr, and_self, ↓reduceIte]
    apply evalPromise_local g α α (fun _ => none) (evalGraph g α rank maxS) p
    · intro d hd
      have hlt := hvalid p hp d hd
      omega
    · intro _ _; rfl
  | succ k =>
    simp only [evalGraph, hp, hr, and_self, ↓reduceIte]
    apply evalPromise_local g α α (evalGraph g α rank k) (evalGraph g α rank maxS) p
    · intro d hd
      have hlt : rank d < k + 1 := hr ▸ hvalid p hp d hd
      exact evalGraph_stable g α rank d (by omega) (by omega)
    · intro _ _; rfl

/-- Helper for strong induction on `rank₁ p` proving Order Independence. -/
private theorem stratification_independent_aux {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V)
    (rank₁ rank₂ : P → Nat) (M₁ M₂ : Nat)
    (hv₁ : ValidStratification g rank₁) (hv₂ : ValidStratification g rank₂)
    (hb₁ : ∀ p ∈ g.promises, rank₁ p ≤ M₁) (hb₂ : ∀ p ∈ g.promises, rank₂ p ≤ M₂) :
    ∀ (k : Nat) (p : P), p ∈ g.promises → rank₁ p ≤ k →
      evalGraph g α rank₁ M₁ p = evalGraph g α rank₂ M₂ p
  | 0, p, hp, hle => by
      rw [evalGraph_fixed_point g α rank₁ M₁ hv₁ hb₁ p hp,
          evalGraph_fixed_point g α rank₂ M₂ hv₂ hb₂ p hp]
      apply evalPromise_local g α α _ _ p
      · intro d hd
        have hlt := hv₁ p hp d hd
        omega
      · intro _ _; rfl
  | k + 1, p, hp, hle => by
      rw [evalGraph_fixed_point g α rank₁ M₁ hv₁ hb₁ p hp,
          evalGraph_fixed_point g α rank₂ M₂ hv₂ hb₂ p hp]
      apply evalPromise_local g α α _ _ p
      · intro d hd
        have hd_mem : d ∈ g.promises := (List.mem_filter.mp hd).1
        have hlt := hv₁ p hp d hd
        exact stratification_independent_aux g α rank₁ rank₂ M₁ M₂ hv₁ hv₂ hb₁ hb₂ k d hd_mem (by omega)
      · intro _ _; rfl

/-- LAW IV (ORDER INDEPENDENCE):
    Any two valid stratifications of `g` produce the EXACT same resolved body `Option B`
    for every promise `p ∈ g.promises`, for ANY payload `B` and ANY assessment type `V`! -/
theorem stratification_independent {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α : Assessment A P V)
    (rank₁ rank₂ : P → Nat) (M₁ M₂ : Nat)
    (hv₁ : ValidStratification g rank₁) (hv₂ : ValidStratification g rank₂)
    (hb₁ : ∀ p ∈ g.promises, rank₁ p ≤ M₁) (hb₂ : ∀ p ∈ g.promises, rank₂ p ≤ M₂)
    (p : P) (hp : p ∈ g.promises) :
    evalGraph g α rank₁ M₁ p = evalGraph g α rank₂ M₂ p :=
  stratification_independent_aux g α rank₁ rank₂ M₁ M₂ hv₁ hv₂ hb₁ hb₂ (rank₁ p) p hp (Nat.le_refl _)

/-- Helper: causal reachability along `+LeadsTo` in `Φ(g)` is non-decreasing in any valid rank,
    and strictly increasing along any non-empty path. -/
private theorem causalReach_rank_le {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (rank : P → Nat) (hvalid : ValidStratification g rank) :
    ∀ {x y : SstNode A P}, CausalReach (projectSst g) x y →
      ∀ (a b : P), x = .promise a → y = .promise b → rank a ≤ rank b := by
  intro x y hreach
  induction hreach with
  | refl _ =>
    intro a b ha hb
    rw [ha] at hb; cases hb; exact Nat.le_refl _
  | @step u v w hedge _ ih =>
    intro a b hu hw
    obtain ⟨p, hp, d, hd, hu', hv'⟩ := leadsTo_gives_dep g hedge
    rw [hu] at hu'; cases hu'
    have hlt : rank a < rank p := hvalid p hp a hd
    have hle : rank p ≤ rank b := ih p b hv' hw
    omega

/-- F1 CAUSAL DAG THEOREM (Zero Closed Timelike Curves in Semantic Spacetime γ(3,4)):
    Under any valid stratification, no promise `p` can causally precede itself via a
    non-empty `+LeadsTo` path in `Φ(g)`. -/
theorem causal_dag_no_closed_timelike_curve {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (rank : P → Nat) (hvalid : ValidStratification g rank)
    (p mid : P)
    (hstep : (projectSst g).hasEdge (.promise p) .leadsTo (.promise mid))
    (hrest : CausalReach (projectSst g) (.promise mid) (.promise p)) : False := by
  obtain ⟨pm, hpm, dm, hdm, hp_eq, hmid_eq⟩ := leadsTo_gives_dep g hstep
  cases hp_eq; cases hmid_eq
  have hlt : rank p < rank mid := hvalid mid hpm p hdm
  have hle : rank mid ≤ rank p := causalReach_rank_le g rank hvalid hrest mid p rfl rfl
  omega

end Baugr
