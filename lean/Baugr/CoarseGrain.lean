/-
  Baugr.CoarseGrain — Observer Coarse-Graining G & Coarse-Graining Directories

  Derived directly from Burgess (2015), "Spacetimes with Semantics (II)" (arXiv:1505.01716v1):
    - §3.3 (L1124–1193): Treating a collection of agents as a single superagent is an
      OBSERVER'S CHOICE — no hardcoded `isOpaque` or `Containment` tree needed!
    - §3.5 (L1605–1815): Coarse-graining `G : A → M` collapses fine-grain agents into
      coarse grains `M`, dropping purely interior promises (all targets map to the same
      grain as `source`) and mapping exterior promises to scale `M`.
    - Def. L1736 & Lemma L1769 & Reduction Law L1914: The information lost during coarse-graining
      is captured EXACTLY by the coarse-graining directory `directoryOf G ag`, giving a
      lossless partition of every original directional!
-/
import Baugr.Core
import Baugr.Compose

namespace Baugr

/-- A directional `d` is strictly interior to a grain under observer coarse-graining `G : A → M`
    iff every addressed target lies in the exact same coarse grain as `d.source`
    (and `d` has at least one target, or has empty target — i.e., `∀ t ∈ d.target, G t = G d.source`). -/
def isInteriorUnder {A M B C : Type} (G : A → M) (d : Directional A B C) : Prop :=
  ∀ t ∈ d.target, G t = G d.source

/-- A directional `d` is exterior under observer coarse-graining `G : A → M`
    iff at least one addressed target lies outside `d.source`'s coarse grain. -/
def isExteriorUnder {A M B C : Type} (G : A → M) (d : Directional A B C) : Prop :=
  ∃ t ∈ d.target, G t ≠ G d.source

instance {A M B C : Type} [DecidableEq M] (G : A → M) (d : Directional A B C) :
    Decidable (isInteriorUnder G d) :=
  inferInstanceAs (Decidable (∀ t ∈ d.target, G t = G d.source))

instance {A M B C : Type} [DecidableEq M] (G : A → M) (d : Directional A B C) :
    Decidable (isExteriorUnder G d) :=
  inferInstanceAs (Decidable (∃ t ∈ d.target, G t ≠ G d.source))

/-- Observer coarse-graining transformation `G : A → M` (`arXiv:1505.01716v1` Def. L1621):
    maps members to scale `M`, drops purely interior directionals, and lifts exterior
    directionals to scale `M` via `Directional.mapId G`. -/
def coarseGrain {A M B C : Type} [DecidableEq M] (G : A → M) (ag : Agent A B C) : Agent M B C :=
  { members := ag.members.map G
    dirs    := (ag.dirs.filter (fun d => decide (isExteriorUnder G d))).map (Directional.mapId G) }

/-- Coarse-graining directory (`arXiv:1505.01716v1` Def. L1736):
    captures the exact fine-grain interior directionals hidden when zooming out by `G`
    (together with the fine-grain exterior originals before quotienting). -/
structure Directory (A B C : Type) where
  interiorDirs : List (Directional A B C)
  exteriorDirs : List (Directional A B C)
  deriving DecidableEq, Repr

/-- Extracts the exact coarse-graining directory of `ag` under observer partition `G`. -/
def directoryOf {A M B C : Type} [DecidableEq M] (G : A → M) (ag : Agent A B C) : Directory A B C :=
  { interiorDirs := ag.dirs.filter (fun d => decide (isInteriorUnder G d))
    exteriorDirs := ag.dirs.filter (fun d => decide (isExteriorUnder G d)) }

-- ============================================================================
-- Universal Laws of Coarse-Graining & Reduction Law
-- ============================================================================

theorem interior_iff_not_exterior {A M B C : Type} (G : A → M) (d : Directional A B C) :
    isInteriorUnder G d ↔ ¬isExteriorUnder G d := by
  unfold isInteriorUnder isExteriorUnder
  constructor
  · rintro hint ⟨t, ht, hne⟩
    exact hne (hint t ht)
  · intro hnot t ht
    by_cases heq : G t = G d.source
    · exact heq
    · exact False.elim (hnot ⟨t, ht, heq⟩)

/-- **Reduction Law (`arXiv:1505.01716v1` Lemma L1769 & Law L1914)**:
    Every original directional `d ∈ ag.dirs` belongs to EITHER `interiorDirs` OR `exteriorDirs`
    of `directoryOf G ag` (and NEVER both) — preserving 100% recoverability of fine-grain detail! -/
theorem reduction_law_partition {A M B C : Type} [DecidableEq M]
    (G : A → M) (ag : Agent A B C) (d : Directional A B C) :
    (d ∈ ag.dirs ↔
      d ∈ (directoryOf G ag).interiorDirs ∨ d ∈ (directoryOf G ag).exteriorDirs) ∧
    ¬(d ∈ (directoryOf G ag).interiorDirs ∧ d ∈ (directoryOf G ag).exteriorDirs) := by
  constructor
  · constructor
    · intro hd
      by_cases hex : isExteriorUnder G d
      · exact Or.inr (List.mem_filter.mpr ⟨hd, decide_eq_true hex⟩)
      · have hint : isInteriorUnder G d := (interior_iff_not_exterior G d).mpr hex
        exact Or.inl (List.mem_filter.mpr ⟨hd, decide_eq_true hint⟩)
    · rintro (hi | he)
      · exact (List.mem_filter.mp hi).1
      · exact (List.mem_filter.mp he).1
  · rintro ⟨hi, he⟩
    have hint : isInteriorUnder G d := of_decide_eq_true (List.mem_filter.mp hi).2
    have hex : isExteriorUnder G d := of_decide_eq_true (List.mem_filter.mp he).2
    exact (interior_iff_not_exterior G d).mp hint hex

/-- Exact relationship between `coarseGrain G ag` and `(directoryOf G ag).exteriorDirs`:
    the coarse-grained exterior promises are literally the `mapId G` image of `exteriorDirs`. -/
theorem coarseGrain_dirs_eq_map_exterior {A M B C : Type} [DecidableEq M]
    (G : A → M) (ag : Agent A B C) :
    (coarseGrain G ag).dirs = (directoryOf G ag).exteriorDirs.map (Directional.mapId G) :=
  rfl

/-- Coarse-graining commutes cleanly with binary agent composition (`compose`). -/
theorem coarseGrain_compose {A M B C : Type} [DecidableEq M]
    (G : A → M) (x y : Agent A B C) :
    coarseGrain G (Agent.compose x y) = Agent.compose (coarseGrain G x) (coarseGrain G y) := by
  simp [coarseGrain, Agent.compose, List.map_append, List.filter_append]

/-- Coarse-graining preserves `AllSelfScoped`, `AllCooperativeScope`, `NonImpersonating`, and `PromiseOnly`. -/
theorem coarseGrain_preserves_allSelfScoped {A M B C : Type} [DecidableEq M]
    (G : A → M) {ag : Agent A B C} (h : ag.AllSelfScoped) :
    (coarseGrain G ag).AllSelfScoped := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact Directional.mapId_preserves_selfScoped G (h d₀ (List.mem_filter.mp hd₀).1)

theorem coarseGrain_preserves_allCooperativeScope {A M B C : Type} [DecidableEq M]
    (G : A → M) {ag : Agent A B C} (h : ag.AllCooperativeScope) :
    (coarseGrain G ag).AllCooperativeScope := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact Directional.mapId_preserves_cooperativeScope G (h d₀ (List.mem_filter.mp hd₀).1)

theorem coarseGrain_preserves_nonImpersonating {A M B C : Type} [DecidableEq M]
    (G : A → M) {ag : Agent A B C} (h : ag.NonImpersonating) :
    (coarseGrain G ag).NonImpersonating := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact List.mem_map_of_mem (h d₀ (List.mem_filter.mp hd₀).1)

theorem coarseGrain_preserves_promiseOnly {A M B C : Type} [DecidableEq M]
    (G : A → M) {ag : Agent A B C} (h : ag.PromiseOnly) :
    (coarseGrain G ag).PromiseOnly := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact h d₀ (List.mem_filter.mp hd₀).1

/-- Functoriality of coarse-graining (`G₂ ∘ G₁`): zooming out in two steps yields the exact
    same members and exterior directionals as zooming out directly by `G₂ ∘ G₁`! -/
theorem coarseGrain_comp {A M₁ M₂ B C : Type} [DecidableEq M₁] [DecidableEq M₂]
    (G₁ : A → M₁) (G₂ : M₁ → M₂) (ag : Agent A B C) :
    coarseGrain G₂ (coarseGrain G₁ ag) = coarseGrain (G₂ ∘ G₁) ag := by
  unfold coarseGrain
  simp only [List.map_map]
  congr 1
  induction ag.dirs with
  | nil => rfl
  | cons d rest ih =>
    by_cases h₂ : isExteriorUnder (G₂ ∘ G₁) d
    · have h₁ : isExteriorUnder G₁ d := by
        rcases h₂ with ⟨t, ht, hne⟩
        refine ⟨t, ht, fun heq => hne ?_⟩
        simp [Function.comp, heq]
      have h₂m : isExteriorUnder G₂ (d.mapId G₁) := by
        rcases h₂ with ⟨t, ht, hne⟩
        exact ⟨G₁ t, List.mem_map_of_mem ht, hne⟩
      simp [List.filter, h₁, h₂, h₂m, Directional.mapId_comp, ih]
    · by_cases h₁ : isExteriorUnder G₁ d
      · have h₂m : ¬isExteriorUnder G₂ (d.mapId G₁) := by
          rintro ⟨m, hm, hne⟩
          rcases List.mem_map.mp hm with ⟨t, ht, rfl⟩
          exact h₂ ⟨t, ht, hne⟩
        simp [List.filter, h₁, h₂, h₂m, ih]
      · simp [List.filter, h₁, h₂, ih]

end Baugr
