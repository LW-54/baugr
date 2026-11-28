/-
  Baugr.Thm.LightCone — Canonical Functor Φ Well-Formedness (T5d) and
  Reverse Causal Light-Cone Perturbation Containment (Law III / T6)
  over arbitrary resolved body `B` and arbitrary subjective assessment `V`!
-/
import Baugr.Projection

namespace Baugr

/-- T5d: The canonical projection functor `Φ : PromiseGraph → γ(3,4)` ALWAYS emits
    a strictly well-formed Semantic Spacetime graph. -/
theorem projectSst_wellFormed {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) : (projectSst g).WellFormed := by
  intro e he
  simp only [projectSst, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap] at he
  rcases he with (((⟨a, _, ha⟩ | ⟨p, _, hp⟩) | ⟨p, _, hp⟩) | ⟨p, _, d, _, hd⟩)
  · cases hpar : g.containment.parent a with
    | none => simp [hpar] at ha
    | some s =>
      simp only [hpar, Option.some.injEq] at ha
      subst ha
      rfl
  · subst hp; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · subst hd; rfl

/-- Helper: every normalized `+LeadsTo` edge in `Φ(g)` originates from a static dependency `d ∈ deps g p`. -/
theorem leadsTo_gives_dep {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) {x y : SstNode A P}
    (hedge : (projectSst g).hasEdge x .leadsTo y) :
    ∃ p ∈ g.promises, ∃ d ∈ deps g p, x = .promise d ∧ y = .promise p := by
  rcases hedge with hdir | hinv
  · simp only [projectSst, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap] at hdir
    rcases hdir with (((⟨a, _, ha⟩ | ⟨p, _, hp⟩) | ⟨p, _, hp⟩) | ⟨p, hp, d, hd, heq⟩)
    · cases hpar : g.containment.parent a <;> simp [hpar] at ha
    · cases hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp <;> cases hp
    · cases heq
      exact ⟨p, hp, d, hd, rfl, rfl⟩
  · simp only [LinkKind.inv, projectSst, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap] at hinv
    rcases hinv with (((⟨a, _, ha⟩ | ⟨p, _, hp⟩) | ⟨p, _, hp⟩) | ⟨p, _, d, _, heq⟩)
    · cases hpar : g.containment.parent a <;> simp [hpar] at ha
    · cases hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp <;> cases hp
    · cases heq

/-- Helper: every dependency `d ∈ deps g p` for `p ∈ g.promises` appears as a `+LeadsTo` edge in `Φ(g)`. -/
theorem dep_gives_leadsTo {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) {p d : P}
    (hp : p ∈ g.promises) (hd : d ∈ deps g p) :
    (projectSst g).hasEdge (.promise d) .leadsTo (.promise p) := by
  apply Or.inl
  simp only [projectSst, List.mem_append, List.mem_flatMap, List.mem_map]
  right
  exact ⟨p, hp, d, hd, rfl⟩

/-- Local congruence of `evalPromise`: if states and assessments agree on every `d ∈ deps g p`,
    `evalPromise` yields the exact same `Option B`. -/
theorem evalPromise_local {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α₁ α₂ : Assessment A P V) (S₁ S₂ : State P B) (p : P)
    (hS : ∀ d ∈ deps g p, S₁ d = S₂ d)
    (hα : ∀ d ∈ deps g p, α₁ (g.promiser p) d = α₂ (g.promiser p) d) :
    evalPromise g α₁ S₁ p = evalPromise g α₂ S₂ p := by
  dsimp only [evalPromise]
  congr 1
  apply List.map_congr_left
  intro d hd
  rw [hS d hd, hα d hd]

/-- T6 (LAW III — REVERSE LIGHT-CONE PERTURBATION CONTAINMENT):
    For ANY assessment type `V` and ANY two observer-local assessments `α₁, α₂ : A → P → V`
    that agree on every promise `d` in the reverse causal light cone `J⁻(p)` of `Φ(g)`,
    single-pass stratified evaluation produces the EXACT same resolved body `Option B` for `p`! -/
theorem perturbation_in_reverse_cone {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α₁ α₂ : Assessment A P V) (rank : P → Nat) :
    ∀ (s : Nat) (p : P),
      (∀ d, CausalReach (projectSst g) (.promise d) (.promise p) → ∀ obs, α₁ obs d = α₂ obs d) →
      evalGraph g α₁ rank s p = evalGraph g α₂ rank s p
  | 0, p, hagree => by
      simp only [evalGraph]
      split
      · next hcond =>
        apply evalPromise_local g α₁ α₂ (fun _ => none) (fun _ => none) p
        · intro _ _; rfl
        · intro d hd
          exact hagree d (.step (dep_gives_leadsTo g hcond.1 hd) (.refl _)) (g.promiser p)
      · rfl
  | s + 1, p, hagree => by
      simp only [evalGraph]
      split
      · next hcond =>
        apply evalPromise_local g α₁ α₂ (evalGraph g α₁ rank s) (evalGraph g α₂ rank s) p
        · intro d hd
          apply perturbation_in_reverse_cone g α₁ α₂ rank s d
          intro q hq obs
          exact hagree q (CausalReach.trans hq (.step (dep_gives_leadsTo g hcond.1 hd) (.refl _))) obs
        · intro d hd
          exact hagree d (.step (dep_gives_leadsTo g hcond.1 hd) (.refl _)) (g.promiser p)
      · exact perturbation_in_reverse_cone g α₁ α₂ rank s p hagree

end Baugr
