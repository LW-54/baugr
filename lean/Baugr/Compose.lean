/-
  Baugr.Compose — Binary Agent Composition Algebra (`compose : Agent → Agent → Agent`)

  Composing two agents `x` and `y` yields a single agent `compose x y` (a superagent
  treated identically to any atomic agent), enabling inductive multi-agent composition:
    `compose (compose A B) C`.

  Properties split cleanly into three algebraic classes under `compose`:
    1. Preserved / Local (`P x → P y → P (compose x y)`): proved here.
    2. Boundary-Checked (`P x → P y → CrossCompat x y → P (compose x y)`): e.g. CompleteInfo.
    3. Emergent (`¬P x ∧ ¬P y` yet `P (compose x y)`): proved in Binding.lean & Conditional.lean!
-/
import Baugr.Core

namespace Baugr

namespace Agent

/-- Binary composition of two agents into a single superagent (`x ⊕ y`). -/
def compose {A B C : Type} (x y : Agent A B C) : Agent A B C :=
  { members := x.members ++ y.members
    dirs    := x.dirs ++ y.dirs }

-- ============================================================================
-- Monoid Structure (exact associativity & unit; set-extensional commutativity)
-- ============================================================================

theorem compose_empty_left {A B C : Type} (x : Agent A B C) :
    compose empty x = x := by
  cases x; simp [compose, empty]

theorem compose_empty_right {A B C : Type} (x : Agent A B C) :
    compose x empty = x := by
  cases x; simp [compose, empty]

theorem compose_assoc {A B C : Type} (x y z : Agent A B C) :
    compose (compose x y) z = compose x (compose y z) := by
  cases x; cases y; cases z; simp [compose, List.append_assoc]

theorem mem_members_compose {A B C : Type} {x y : Agent A B C} {a : A} :
    a ∈ (compose x y).members ↔ a ∈ x.members ∨ a ∈ y.members :=
  List.mem_append

theorem mem_dirs_compose {A B C : Type} {x y : Agent A B C} {d : Directional A B C} :
    d ∈ (compose x y).dirs ↔ d ∈ x.dirs ∨ d ∈ y.dirs :=
  List.mem_append

theorem compose_members_comm {A B C : Type} (x y : Agent A B C) (a : A) :
    a ∈ (compose x y).members ↔ a ∈ (compose y x).members := by
  simp [mem_members_compose, Or.comm]

theorem compose_dirs_comm {A B C : Type} (x y : Agent A B C) (d : Directional A B C) :
    d ∈ (compose x y).dirs ↔ d ∈ (compose y x).dirs := by
  simp [mem_dirs_compose, Or.comm]

theorem mapId_compose {A₁ A₂ B C : Type} (f : A₁ → A₂) (x y : Agent A₁ B C) :
    (compose x y).mapId f = compose (x.mapId f) (y.mapId f) := by
  simp [compose, mapId, List.map_append]

theorem viewOf_compose {A B C : Type} [DecidableEq A] (x y : Agent A B C) (obs : A) :
    (compose x y).viewOf obs = x.viewOf obs ++ y.viewOf obs := by
  simp [viewOf, fragmentsFor, compose, List.filter_append]

-- ============================================================================
-- Class 1: Locally Preserved Properties (Exact Biconditionals!)
-- ============================================================================

theorem compose_allSelfScoped_iff {A B C : Type} (x y : Agent A B C) :
    (compose x y).AllSelfScoped ↔ x.AllSelfScoped ∧ y.AllSelfScoped := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
           fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨hx, hy⟩ d hd
    rcases List.mem_append.mp hd with hdx | hdy
    · exact hx d hdx
    · exact hy d hdy

theorem compose_allCooperativeScope_iff {A B C : Type} (x y : Agent A B C) :
    (compose x y).AllCooperativeScope ↔ x.AllCooperativeScope ∧ y.AllCooperativeScope := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
           fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨hx, hy⟩ d hd
    rcases List.mem_append.mp hd with hdx | hdy
    · exact hx d hdx
    · exact hy d hdy

theorem compose_promiseOnly_iff {A B C : Type} (x y : Agent A B C) :
    (compose x y).PromiseOnly ↔ x.PromiseOnly ∧ y.PromiseOnly := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
           fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨hx, hy⟩ d hd
    rcases List.mem_append.mp hd with hdx | hdy
    · exact hx d hdx
    · exact hy d hdy

/-- `NonImpersonating` lifts compositionally: if `x` only speaks for `x`'s members and `y` only
    speaks for `y`'s members, then `compose x y` only speaks for `(compose x y).members`. -/
theorem compose_nonImpersonating {A B C : Type} {x y : Agent A B C}
    (hx : x.NonImpersonating) (hy : y.NonImpersonating) :
    (compose x y).NonImpersonating := by
  intro d hd
  rcases List.mem_append.mp hd with hdx | hdy
  · exact List.mem_append_left _ (hx d hdx)
  · exact List.mem_append_right _ (hy d hdy)

/-- Disjoint agent membership (no member identity collision between `x` and `y`). -/
def DisjointMembers {A B C : Type} (x y : Agent A B C) : Prop :=
  ∀ a, a ∈ x.members → a ∉ y.members

/-- Whenever neither side speaks for the other's members, `NonImpersonating (compose x y)`
    decomposes cleanly back into `x.NonImpersonating ∧ y.NonImpersonating`! -/
theorem compose_nonImpersonating_disjoint_iff {A B C : Type} {x y : Agent A B C}
    (hnoXtoY : ∀ d ∈ x.dirs, d.source ∉ y.members)
    (hnoYtoX : ∀ d ∈ y.dirs, d.source ∉ x.members) :
    (compose x y).NonImpersonating ↔ x.NonImpersonating ∧ y.NonImpersonating := by
  constructor
  · intro h
    constructor
    · intro d hd
      rcases List.mem_append.mp (h d (List.mem_append_left _ hd)) with hx | hy
      · exact hx
      · exact False.elim (hnoXtoY d hd hy)
    · intro d hd
      rcases List.mem_append.mp (h d (List.mem_append_right _ hd)) with hx | hy
      · exact False.elim (hnoYtoX d hd hx)
      · exact hy
  · rintro ⟨hx, hy⟩
    exact compose_nonImpersonating hx hy

/-- Notice `ClosedTargets` is an example of a property that can EMERGE under `compose`:
    `x` may target members of `y` and `y` may target members of `x`, so neither `x` nor `y`
    is closed alone, yet `compose x y` IS closed! -/
theorem compose_closedTargets_of_closed {A B C : Type} {x y : Agent A B C}
    (hx : x.ClosedTargets) (hy : y.ClosedTargets) :
    (compose x y).ClosedTargets := by
  intro d hd t ht
  rcases List.mem_append.mp hd with hdx | hdy
  · exact List.mem_append_left _ (hx d hdx t ht)
  · exact List.mem_append_right _ (hy d hdy t ht)

/-- Compositional fold over an arbitrary list of agents (by binary induction). -/
def composeAll {A B C : Type} (ags : List (Agent A B C)) : Agent A B C :=
  ags.foldl compose empty

end Agent

end Baugr
