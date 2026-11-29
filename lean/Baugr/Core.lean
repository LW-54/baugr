/-
  Baugr.Core — Pure Minimal Primitives of Bergstra–Burgess Promise Theory

  Derived directly from primary sources:
    - Bergstra & Burgess (2008), "A Static Theory of Promises" (arXiv:0810.3294v5)
    - Bergstra & Burgess (2014), "Promises, Impositions, and other Directionals" (arXiv:1401.3381v1)
    - Burgess (2014), "Spacetimes with Semantics (I)" (arXiv:1411.5563)
    - Burgess (2015), "Spacetimes with Semantics (II)" (arXiv:1505.01716v1)
    - Burgess (2026), "Quantitative Promise Theory" (arXiv:2606.08552v1)

  Design discipline:
    - 100% parametric over arbitrary identifier type `A`, body type `B`, and condition type `C`.
    - Strictly 3 canonical directionals: `offer` (+), `accept` (-), `impose` (!).
    - Zero hardcoded overlap function, zero hardcoded condition AST, zero hardcoded
      containment/opacity/adjacency flags (all emergent from agents, promises, and scopes).
-/

namespace Baugr

/-- The three canonical Bergstra–Burgess directionals (`arXiv:1401.3381v1` §§1–2):
    - `offer`  (`+`): promiser voluntarily offers/provides a behavior about itself.
    - `accept` (`-`): promiser voluntarily accepts/uses/relies upon a behavior.
    - `impose` (`!`): source requests/induces/proposes/warns a target (non-obligatory). -/
inductive DirKind where
  | offer
  | accept
  | impose
  deriving DecidableEq, Repr

namespace DirKind

/-- True iff this directional is a promise (`+` or `-`), as opposed to an imposition (`!`). -/
def isPromise : DirKind → Bool
  | .offer  => true
  | .accept => true
  | .impose => false

/-- True iff two directionals have opposite promise polarities (`+` meets `-`).
    Impositions (`!`) never form bilateral promise polarity pairs. -/
def isOppositePromise : DirKind → DirKind → Bool
  | .offer,  .accept => true
  | .accept, .offer  => true
  | _,       _       => false

theorem isOppositePromise_symm (k₁ k₂ : DirKind) :
    isOppositePromise k₁ k₂ = isOppositePromise k₂ k₁ := by
  cases k₁ <;> cases k₂ <;> rfl

theorem isOppositePromise_irrefl (k : DirKind) :
    isOppositePromise k k = false := by
  cases k <;> rfl

theorem isOppositePromise_impose_left (k : DirKind) :
    isOppositePromise .impose k = false := by
  cases k <;> rfl

theorem isOppositePromise_impose_right (k : DirKind) :
    isOppositePromise k .impose = false := by
  cases k <;> rfl

theorem isOppositePromise_both_promise {k₁ k₂ : DirKind}
    (h : isOppositePromise k₁ k₂ = true) :
    k₁.isPromise = true ∧ k₂.isPromise = true := by
  cases k₁ <;> cases k₂ <;> simp [isOppositePromise, isPromise] at h ⊢

end DirKind

/-- A single directed utterance (`arXiv:0810.3294v5` §3.2, `1401.3381v1` §4.1):
    `source --(kind, body | cond)--> target / scope`.

    Completely parametric over:
    - `A`: arbitrary agent identifier type (no forced string or format)
    - `B`: arbitrary promise/imposition body type
    - `C`: arbitrary prerequisite condition type (`none` = unconditional, `some c` = conditional `b | c`). -/
structure Directional (A B C : Type) where
  source : A
  kind   : DirKind
  body   : B
  cond   : Option C := none
  target : List A
  scope  : List A
  deriving DecidableEq, Repr

namespace Directional

/-- True iff this directional is a promise (`+` or `-`). -/
def isPromise {A B C : Type} (d : Directional A B C) : Prop :=
  d.kind.isPromise = true

/-- True iff this directional is an imposition (`!`). -/
def isImposition {A B C : Type} (d : Directional A B C) : Prop :=
  d.kind = .impose

/-- True iff this directional carries an explicit prerequisite condition (`b | c`). -/
def isConditional {A B C : Type} (d : Directional A B C) : Prop :=
  d.cond.isSome = true

/-- True iff agent `a` lies in the visibility scope `σ` of `d`. -/
def inScope {A B C : Type} (a : A) (d : Directional A B C) : Prop :=
  a ∈ d.scope

/-- True iff agent `a` is an addressed target/promisee of `d`. -/
def targets {A B C : Type} (a : A) (d : Directional A B C) : Prop :=
  a ∈ d.target

/-- Fundamental Bergstra–Burgess scope rule (`arXiv:1401.3381v1` L663):
    the originating agent is always in the scope of its own directional (`source ∈ σ`). -/
def SelfScoped {A B C : Type} (d : Directional A B C) : Prop :=
  d.source ∈ d.scope

/-- Normal cooperative scope discipline (`T ∪ {source} ⊆ σ`):
    both the originator and every addressed target are in the visibility scope. -/
def CooperativeScope {A B C : Type} (d : Directional A B C) : Prop :=
  d.source ∈ d.scope ∧ ∀ t ∈ d.target, t ∈ d.scope

/-- Surprise directional (`arXiv:0810.3294v5` L722–727, e.g. surprise birthday party):
    some addressed target lies outside `scope`, so the target remains unaware of `d`. -/
def HasHiddenTarget {A B C : Type} (d : Directional A B C) : Prop :=
  ∃ t ∈ d.target, t ∉ d.scope

/-- Deterministic identifier embedding (`mapId f`): lifts a directional from local ID type `A₁`
    into a shared ID type `A₂` without forcing any global naming format. -/
def mapId {A₁ A₂ B C : Type} (f : A₁ → A₂) (d : Directional A₁ B C) : Directional A₂ B C :=
  { source := f d.source
    kind   := d.kind
    body   := d.body
    cond   := d.cond
    target := d.target.map f
    scope  := d.scope.map f }

theorem mapId_id {A B C : Type} (d : Directional A B C) :
    d.mapId id = d := by
  cases d; simp [mapId]

theorem mapId_comp {A₁ A₂ A₃ B C : Type} (g : A₂ → A₃) (f : A₁ → A₂) (d : Directional A₁ B C) :
    (d.mapId f).mapId g = d.mapId (g ∘ f) := by
  cases d; simp [mapId, List.map_map]

theorem mapId_preserves_selfScoped {A₁ A₂ B C : Type} (f : A₁ → A₂) {d : Directional A₁ B C}
    (h : d.SelfScoped) : (d.mapId f).SelfScoped :=
  List.mem_map_of_mem h

theorem mapId_preserves_cooperativeScope {A₁ A₂ B C : Type} (f : A₁ → A₂) {d : Directional A₁ B C}
    (h : d.CooperativeScope) : (d.mapId f).CooperativeScope := by
  refine ⟨List.mem_map_of_mem h.1, ?_⟩
  intro t ht
  rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
  exact List.mem_map_of_mem (h.2 t₀ ht₀)

theorem cooperativeScope_implies_selfScoped {A B C : Type} {d : Directional A B C}
    (h : d.CooperativeScope) : d.SelfScoped := h.1

theorem cooperativeScope_not_hiddenTarget {A B C : Type} {d : Directional A B C}
    (h : d.CooperativeScope) : ¬d.HasHiddenTarget := by
  rintro ⟨t, ht, hns⟩
  exact hns (h.2 t ht)

instance {A B C : Type} (d : Directional A B C) : Decidable d.isPromise :=
  inferInstanceAs (Decidable (d.kind.isPromise = true))

instance {A B C : Type} [DecidableEq A] (d : Directional A B C) : Decidable d.SelfScoped :=
  inferInstanceAs (Decidable (d.source ∈ d.scope))

instance {A B C : Type} [DecidableEq A] (d : Directional A B C) : Decidable d.CooperativeScope :=
  inferInstanceAs (Decidable (d.source ∈ d.scope ∧ ∀ t ∈ d.target, t ∈ d.scope))

end Directional

/-- Promise fragmentation (`arXiv:1401.3381v1` L677–684):
    the exact list of directional fragments visible to observing agent `obs`
    from a collection `dirs` (strictly those whose scope contains `obs`). -/
def fragmentsFor {A B C : Type} [DecidableEq A]
    (obs : A) (dirs : List (Directional A B C)) : List (Directional A B C) :=
  dirs.filter (fun d => decide (obs ∈ d.scope))

theorem mem_fragmentsFor {A B C : Type} [DecidableEq A]
    {obs : A} {dirs : List (Directional A B C)} {d : Directional A B C} :
    d ∈ fragmentsFor obs dirs ↔ d ∈ dirs ∧ obs ∈ d.scope := by
  simp [fragmentsFor]

/-- An autonomous Agent (equivalently a composite Superagent — there is no separate type!):
    - `members`: the atomic agent identities encompassed by this agent (singleton `[a]` for an
      atomic agent; union of members for a composed superagent).
    - `dirs`: the directionals declared by this agent (or its constituent members).

    Because an atomic agent and a composed superagent share the exact same type `Agent A B C`,
    binary composition `compose : Agent → Agent → Agent` scales inductively:
    `compose (compose A B) C`. -/
structure Agent (A B C : Type) where
  members : List A
  dirs    : List (Directional A B C)
  deriving DecidableEq, Repr

namespace Agent

/-- The empty agent (identity element of binary composition). -/
def empty {A B C : Type} : Agent A B C :=
  { members := [], dirs := [] }

/-- Constructs a single atomic agent with identity `id` and its declared directionals `dirs`. -/
def atomic {A B C : Type} (id : A) (dirs : List (Directional A B C)) : Agent A B C :=
  { members := [id], dirs := dirs }

/-- Deterministic identifier embedding on an entire `Agent`, allowing heterogeneous modules
    with completely independent local ID types `A₁`, `A₂` to embed into a shared ID type `A`. -/
def mapId {A₁ A₂ B C : Type} (f : A₁ → A₂) (ag : Agent A₁ B C) : Agent A₂ B C :=
  { members := ag.members.map f
    dirs    := ag.dirs.map (Directional.mapId f) }

theorem mapId_id {A B C : Type} (ag : Agent A B C) :
    ag.mapId id = ag := by
  cases ag with
  | mk ms ds =>
    simp only [mapId, List.map_id]
    congr 1
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      simp [Directional.mapId_id, ih]

theorem mapId_comp {A₁ A₂ A₃ B C : Type} (g : A₂ → A₃) (f : A₁ → A₂) (ag : Agent A₁ B C) :
    (ag.mapId f).mapId g = ag.mapId (g ∘ f) := by
  cases ag with
  | mk ms ds =>
    simp only [mapId, List.map_map]
    congr 1
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      simp [Directional.mapId_comp, ih]

/-- Local view of agent `obs` within agent/system `ag`: strictly the fragments in `obs`'s scope. -/
def viewOf {A B C : Type} [DecidableEq A] (ag : Agent A B C) (obs : A) :
    List (Directional A B C) :=
  fragmentsFor obs ag.dirs

-- ============================================================================
-- Granular Local Agent Properties (each independently provable / refutable!)
-- ============================================================================

/-- Every directional in `ag` includes its own originator in its visibility scope (`source ∈ σ`). -/
def AllSelfScoped {A B C : Type} (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, d.SelfScoped

/-- Every directional in `ag` includes both its originator and all targets in scope (`T ∪ {s} ⊆ σ`). -/
def AllCooperativeScope {A B C : Type} (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, d.CooperativeScope

/-- Axiom of Autonomy (Non-Impersonation): every directional in `ag` originates strictly from
    one of `ag`'s own members (no member speaks on behalf of an external agent). -/
def NonImpersonating {A B C : Type} (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, d.source ∈ ag.members

/-- Purely promissory agent: emits no impositions (`!`), only voluntary `+` / `-` promises. -/
def PromiseOnly {A B C : Type} (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, d.isPromise

/-- All targets referenced by directionals in `ag` are closed within `ag.members` (closed system). -/
def ClosedTargets {A B C : Type} (ag : Agent A B C) : Prop :=
  ∀ d ∈ ag.dirs, ∀ t ∈ d.target, t ∈ ag.members

instance {A B C : Type} [DecidableEq A] (ag : Agent A B C) : Decidable ag.AllSelfScoped :=
  inferInstanceAs (Decidable (∀ d ∈ ag.dirs, d.SelfScoped))

instance {A B C : Type} [DecidableEq A] (ag : Agent A B C) : Decidable ag.AllCooperativeScope :=
  inferInstanceAs (Decidable (∀ d ∈ ag.dirs, d.CooperativeScope))

instance {A B C : Type} [DecidableEq A] (ag : Agent A B C) : Decidable ag.NonImpersonating :=
  inferInstanceAs (Decidable (∀ d ∈ ag.dirs, d.source ∈ ag.members))

instance {A B C : Type} (ag : Agent A B C) : Decidable ag.PromiseOnly :=
  inferInstanceAs (Decidable (∀ d ∈ ag.dirs, d.kind.isPromise = true))

instance {A B C : Type} [DecidableEq A] (ag : Agent A B C) : Decidable ag.ClosedTargets :=
  inferInstanceAs (Decidable (∀ d ∈ ag.dirs, ∀ t ∈ d.target, t ∈ ag.members))

theorem mapId_preserves_allSelfScoped {A₁ A₂ B C : Type} (f : A₁ → A₂) {ag : Agent A₁ B C}
    (h : ag.AllSelfScoped) : (ag.mapId f).AllSelfScoped := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact Directional.mapId_preserves_selfScoped f (h d₀ hd₀)

theorem mapId_preserves_nonImpersonating {A₁ A₂ B C : Type} (f : A₁ → A₂) {ag : Agent A₁ B C}
    (h : ag.NonImpersonating) : (ag.mapId f).NonImpersonating := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact List.mem_map_of_mem (h d₀ hd₀)

theorem mapId_preserves_promiseOnly {A₁ A₂ B C : Type} (f : A₁ → A₂) {ag : Agent A₁ B C}
    (h : ag.PromiseOnly) : (ag.mapId f).PromiseOnly := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact h d₀ hd₀

end Agent

end Baugr
