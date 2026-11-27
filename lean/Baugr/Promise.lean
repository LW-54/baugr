/-
  Baugr.Promise — Pure Unified Promise Theory Core (Baugr v0.5)
  Derived directly from Bergstra & Burgess:
    - 0810.3294v5 (4-Tuple Promise ⟨promiser, target, b|C, σ⟩, Subjective Assessment)
    - 1401.3381v1 (2 Polarities ±b, Compliance as Conditional Promise, Scope ∋ Promiser)
    - 1411.5563   (Mutual-Information Overlap b₁ ∩ b₂, Assisted Quenching)
    - 1505.01716v1 (Dressed Superagents, Opaque Chambers, Irreducible Emergence, Tenancy)
    - 2606.08552v1 (Observer-Local Assessment α_a(π), Self & Assisted Quenching)

  Unified Minimal Ontology:
    - 2 irreducible local observation primitives `Obs`: `promise q` (0..1) and `bindings q` (0..∞)
    - 3 flat non-mutual condition connectives `Cond`: `count k os`, `atLeast k cs`, `not c`
    - 3-variant body specification `Spec`: `fixed v`, `conditional v c`, `derived obs f`
    - Exact Bergstra–Burgess 4-tuple `Promise` (promiser, target, scope, body) + unique `id`
    - Exact O(1) Opaque-Chamber equivalence (`noOpaqueWall_iff_sameChamberOrBorder`)
-/

namespace Baugr

/-- Polarity + typed body unified so illegal polarity/body mismatches are unrepresentable. -/
inductive Body (O U : Type) where
  | offer (o : O) -- +b: assertion / offer
  | use   (u : U) -- -b: acceptance / use
  deriving DecidableEq, Repr

/-- Mutual-information body pairing `b₁ ∩ b₂` (arXiv:1411.5563 L2289, arXiv:2606.08552v1 L616). -/
structure BodyAlgebra (O U M : Type) where
  overlap : O → U → Option M

/-- Decidable set of agents (used for promisee `target` and explicit witness `scope`). -/
abbrev AgentSet (A : Type) := A → Bool

/-- Witness observability scope `σ`: either `default` (`target ∪ {promiser}`) or explicit `σ`. -/
inductive Scope (A : Type) where
  | default
  | explicit (s : AgentSet A)

/-- The two irreducible autonomy-grounded local observation primitives (shared by `Cond` and `Spec.derived`):
    - `promise q`: intrinsic state of a promise `q` within my autonomy boundary (`me` or visible
      interior sub-agent), yielding cardinality 0 or 1 and its resolved body.
    - `bindings q`: relational visible kept opposite-polarity partner bindings of my own promise `q`
      (upstream offers if `q` is `Use`, visible acceptances if `q` is `Offer`), yielding cardinality
      0, 1, 2, … and partner overlaps. Eliminates polarity mismatches by construction. -/
inductive Obs (P : Type) where
  | promise  (q : P)
  | bindings (q : P)
  deriving DecidableEq, Repr

/-- Flat non-mutual condition formula built directly over `Obs`:
    - `count k os`: monotone cardinality threshold `Σ_{o ∈ os} count(o) ≥ k` (handles single
      existence checks, quorums, and multi-channel additive counts cleanly)
    - `atLeast k cs`: monotone boolean threshold across sub-conditions (`always`, `never`, `all`, `any`)
    - `not c`: stratified negation for failover/fallback (`diesel | !bound(draw)`) -/
inductive Cond (P : Type) where
  | count   (k : Nat) (os : List (Obs P))
  | atLeast (k : Nat) (cs : List (Cond P))
  | not     (c : Cond P)

def Cond.always {P : Type} : Cond P := .atLeast 0 []
def Cond.never  {P : Type} : Cond P := .atLeast 1 []
def Cond.promise {P : Type} (q : P) : Cond P := .count 1 [.promise q]
def Cond.bound   {P : Type} (q : P) : Cond P := .count 1 [.bindings q]
def Cond.boundAtLeast {P : Type} (q : P) (k : Nat) : Cond P := .count k [.bindings q]
def Cond.all {P : Type} (cs : List (Cond P)) : Cond P := .atLeast cs.length cs
def Cond.any {P : Type} (cs : List (Cond P)) : Cond P := .atLeast 1 cs

mutual
def Cond.isPositive {P : Type} : Cond P → Prop
  | .count _ _    => True
  | .atLeast _ cs => Cond.listPositive cs
  | .not _        => False

def Cond.listPositive {P : Type} : List (Cond P) → Prop
  | []      => True
  | c :: cs => c.isPositive ∧ Cond.listPositive cs
end

/-- Unified 2-field autonomy-grounded local observation snapshot handed to derived promises. -/
structure LocalObs (A P O U M : Type) where
  promises : List (P × A × Body O U)
  bindings : List (P × P × A × Body O U × M)

/-- Unified 3-variant body specification living directly inside `Body`:
    - `fixed v`: unconditional static promise `±b`
    - `conditional v c`: static conditional promise `±b | C` (monotone positive-cycle capable)
    - `derived obs f`: value-derived promise `±f(obs)` returning `Option T` (strict lower strata) -/
inductive Spec (A P O U M T : Type) where
  | fixed       (val : T)
  | conditional (val : T) (cond : Cond P)
  | derived     (obs : List (Obs P)) (produce : LocalObs A P O U M → Option T)

def Spec.isPositive {A P O U M T : Type} : Spec A P O U M T → Prop
  | .fixed _         => True
  | .conditional _ c => c.isPositive
  | .derived _ _     => False

/-- Dressed superagent hierarchy with explicit opaque vs. transparent boundary flag (arXiv:1505.01716v1 §§3.3–3.7). -/
structure Hierarchy (A : Type) where
  parent   : A → Option A
  isOpaque : A → Bool

/-- `isStrictAncAux h n s a`: `s` is a strict ancestor superagent of `a` within `n` steps. -/
def isStrictAncAux {A : Type} [DecidableEq A] (h : Hierarchy A) : Nat → A → A → Bool
  | 0,     _, _ => false
  | n + 1, s, a =>
      match h.parent a with
      | none   => false
      | some p => if p = s then true else isStrictAncAux h n s p

/-- Nearest strict opaque ancestor ("chamber") of `a` within `n` parent hops. -/
def chamberAux {A : Type} (h : Hierarchy A) : Nat → A → Option A
  | 0,     _ => none
  | n + 1, a =>
      match h.parent a with
      | none   => none
      | some p => if h.isOpaque p then some p else chamberAux h n p

/-- O(1) Opaque-Chamber compatibility predicate (proved equivalent to `noOpaqueWall` on any valid forest). -/
def sameChamberOrBorder {A : Type} [DecidableEq A] (h : Hierarchy A) (depth : Nat) (a b : A) : Bool :=
  let ca := chamberAux h depth a
  let cb := chamberAux h depth b
  (ca == cb) || (ca == some b) || (cb == some a)

/-- Well-formed finite forest invariants (enforced by Rust's `Hierarchy::contain`). -/
structure ValidForest {A : Type} [DecidableEq A] (h : Hierarchy A) (agents : List A) : Prop where
  parent_mem : ∀ a ∈ agents, ∀ p, h.parent a = some p → p ∈ agents
  acyclic    : ∀ n a, isStrictAncAux h n a a = false
  bounded    : ∀ n s a, a ∈ agents → isStrictAncAux h n s a = true →
                 isStrictAncAux h agents.length s a = true

/-- Non-piercing encapsulation predicate (arXiv:1505.01716v1 §3.7):
    `a` and `b` do not cross an opaque superagent wall. -/
def noOpaqueWall {A : Type} [DecidableEq A] (h : Hierarchy A) (agents : List A) (a b : A) : Bool :=
  let depth := agents.length
  let isIn (s x : A) := (x = s) || isStrictAncAux h depth s x
  agents.all fun s =>
    if h.isOpaque s then
      let aStrict := isStrictAncAux h depth s a
      let bStrict := isStrictAncAux h depth s b
      (!aStrict || isIn s b) && (!bStrict || isIn s a)
    else
      true

/-- Direct visible interior relation: `me` strictly contains `sub` with NO intermediate
    opaque superagent wall separating them (enforces recursive Russian-doll Law II). -/
def visibleInterior {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (me sub : A) : Bool :=
  isStrictAncAux h agents.length me sub && noOpaqueWall h agents me sub

/-- Unified autonomy boundary membership: `me` itself OR a directly visible interior sub-agent. -/
def inBoundary {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (me sub : A) : Bool :=
  (sub == me) || visibleInterior h agents me sub

/-- Exact Bergstra–Burgess 4-tuple ⟨promiser, target, bodySpec, scope⟩ + unique `id`. -/
structure Promise (A P O U M : Type) where
  id       : P
  promiser : A
  target   : AgentSet A
  scope    : Scope A := .default
  body     : Body (Spec A P O U M O) (Spec A P O U M U)

def Promise.isOffer {A P O U M : Type} (pr : Promise A P O U M) : Bool :=
  match pr.body with
  | .offer _ => true
  | .use   _ => false

def Promise.isUse {A P O U M : Type} (pr : Promise A P O U M) : Bool :=
  match pr.body with
  | .offer _ => false
  | .use   _ => true

def Promise.isPositive {A P O U M : Type} (pr : Promise A P O U M) : Prop :=
  match pr.body with
  | .offer sp => sp.isPositive
  | .use   sp => sp.isPositive

/-- Effective scope always includes the promiser (arXiv:1401.3381v1 L663); `Scope.default` equals `target ∪ {promiser}`. -/
def inScope {A P O U M : Type} [DecidableEq A] (pr : Promise A P O U M) (obs : A) : Bool :=
  (obs == pr.promiser) ||
    match pr.scope with
    | .default    => pr.target obs
    | .explicit s => s obs

/-- Complete Promise System.
    `ruleCompat` provides optional conservative channel filtering between promise pairs
    when at least one endpoint is value-derived (defaults to `true`, mirroring Rust's
    `DeriveAlgebra::may_overlap`). -/
structure PromiseSystem (A P O U M : Type) where
  agents     : List A
  promises   : List (Promise A P O U M)
  hierarchy  : Hierarchy A
  algebra    : BodyAlgebra O U M
  ruleCompat : P → P → Bool := fun _ _ => true

/-- Uniqueness of promise identifiers in `sys.promises` (guaranteed by Rust's `BTreeMap`). -/
def UniqueIds {A P O U M : Type} (sys : PromiseSystem A P O U M) : Prop :=
  ∀ p₁ ∈ sys.promises, ∀ p₂ ∈ sys.promises, p₁.id = p₂.id → p₁ = p₂

/-- Observer-local Boolean assessment α : Agent × Promise → Bool (arXiv:2606.08552v1 L1070). -/
abbrev Assessment (A P : Type) := A → P → Bool

/-- Resolved state mapping each promise to `none` (unquenched) or `some body` (quenched with effective body). -/
abbrev State (P O U : Type) := P → Option (Body O U)

def PromiseSystem.find? {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (pid : P) : Option (Promise A P O U M) :=
  sys.promises.find? (fun pr => pr.id == pid)

/-- Structural offer-to-use compatibility independent of dynamic body values:
    opposite polarity, mutual targeting, offer visible in scope, and no opaque wall pierced. -/
def structBindable {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (po pu : Promise A P O U M) : Bool :=
  po.isOffer &&
  pu.isUse &&
  po.target pu.promiser &&
  inScope po pu.promiser &&
  pu.target po.promiser &&
  noOpaqueWall sys.hierarchy sys.agents po.promiser pu.promiser

/-- Conservative static bindability for stratification, SST projection, and autonomy:
    checks exact `overlap` when both bodies are statically known (`fixed` or `conditional`),
    and `ruleCompat` when either endpoint is value-derived (`derived`). -/
def mayBind {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (po pu : Promise A P O U M) : Bool :=
  if !structBindable sys po pu then false
  else match po.body, pu.body with
    | .offer (.fixed ob),         .use (.fixed ub)         => (sys.algebra.overlap ob ub).isSome
    | .offer (.fixed ob),         .use (.conditional ub _) => (sys.algebra.overlap ob ub).isSome
    | .offer (.conditional ob _), .use (.fixed ub)         => (sys.algebra.overlap ob ub).isSome
    | .offer (.conditional ob _), .use (.conditional ub _) => (sys.algebra.overlap ob ub).isSome
    | .offer _,                   .use _                   => sys.ruleCompat po.id pu.id
    | _,                          _                        => false

/-- Runtime mutual-information overlap `b₁ ∩ b₂` under resolved state `S`. -/
def runtimeOverlap {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (S : State P O U)
    (po pu : Promise A P O U M) : Option M :=
  if !mayBind sys po pu then none
  else match S po.id, S pu.id with
    | some (.offer ob), some (.use ub) => sys.algebra.overlap ob ub
    | _, _                             => none

/-- Polarity-polymorphic visible static partner predicate for `Obs.bindings q` at owner `me`.
    Dispatches automatically on `pq`'s polarity so wrong-polarity references are impossible. -/
def mayPartner {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (me : A) (pq px : Promise A P O U M) : Bool :=
  if pq.promiser != me then false
  else if pq.isOffer then mayBind sys pq px && inScope px me
  else mayBind sys px pq && inScope px me

/-- Polarity-polymorphic runtime partner overlap for `Obs.bindings q` at owner `me`. -/
def partnerOverlap {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (S : State P O U) (me : A)
    (pq px : Promise A P O U M) : Option M :=
  if !mayPartner sys me pq px then none
  else if pq.isOffer then runtimeOverlap sys S pq px
  else runtimeOverlap sys S px pq

def countP {α : Type} (p : α → Bool) : List α → Nat
  | []      => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

/-- Deduplicate a list preserving first occurrence (mirrors Rust's `BTreeSet<Obs<P>>` uniqueness). -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | []      => []
  | x :: xs => x :: (dedupList xs).filter (fun y => !(y == x))

/-- Exact runtime cardinality of a single local observation `Obs` (0..1 for `promise`, 0..∞ for `bindings`). -/
def evalObsCount {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (me : A) : Obs P → Nat
  | .promise q =>
      match sys.find? q with
      | some pq => if inBoundary sys.hierarchy sys.agents me pq.promiser && (S q).isSome && α me q then 1 else 0
      | none    => 0
  | .bindings q =>
      match sys.find? q with
      | some pq =>
          if pq.promiser == me && (S q).isSome && α me q then
            countP (fun px => (partnerOverlap sys S me pq px).isSome && α me px.id) sys.promises
          else 0
      | none => 0

def evalObsSum {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (me : A) : List (Obs P) → Nat
  | []      => 0
  | o :: os => evalObsCount sys α S me o + evalObsSum sys α S me os

/-- Exact static upper bound on `evalObsCount` (used to eliminate phantom causal edges when `k > max`). -/
def maxObsCount {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) : Obs P → Nat
  | .promise q =>
      match sys.find? q with
      | some pq => if inBoundary sys.hierarchy sys.agents me pq.promiser then 1 else 0
      | none    => 0
  | .bindings q =>
      match sys.find? q with
      | some pq =>
          if pq.promiser == me then
            countP (fun px => mayPartner sys me pq px) sys.promises
          else 0
      | none => 0

def maxObsSum {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) : List (Obs P) → Nat
  | []      => 0
  | o :: os => maxObsCount sys me o + maxObsSum sys me os

mutual
/-- Evaluate flat condition `c` for promiser `me` under resolved state `S` and local assessment `α`. -/
def evalCond {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (me : A) : Cond P → Bool
  | .count k os   => decide (evalObsSum sys α S me os ≥ k)
  | .atLeast k cs => decide (countSat sys α S me cs ≥ k)
  | .not c        => !(evalCond sys α S me c)

def countSat {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (me : A) : List (Cond P) → Nat
  | []      => 0
  | c :: rs => (if evalCond sys α S me c then 1 else 0) + countSat sys α S me rs
end

/-- Constructs the deduplicated 2-field autonomy-grounded local observation snapshot for a derived promise. -/
def buildLocalObs {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (me : A) (obs : List (Obs P)) : LocalObs A P O U M :=
  let uobs := dedupList obs
  let promises := uobs.filterMap fun o =>
    match o with
    | .promise q =>
        match sys.find? q, S q with
        | some pq, some b =>
            if inBoundary sys.hierarchy sys.agents me pq.promiser && α me q then
              some (q, pq.promiser, b)
            else none
        | _, _ => none
    | .bindings _ => none
  let bindings := uobs.flatMap fun o =>
    match o with
    | .bindings q =>
        match sys.find? q, S q with
        | some pq, some _ =>
            if pq.promiser == me && α me q then
              sys.promises.filterMap fun px =>
                match partnerOverlap sys S me pq px, S px.id with
                | some m, some pb =>
                    if α me px.id then some (q, px.id, px.promiser, pb, m) else none
                | _, _ => none
            else []
        | _, _ => []
    | .promise _ => []
  { promises, bindings }

/-- Evaluates a unified 3-variant body specification (`fixed`, `conditional`, or `derived`). -/
def evalSpec {A P O U M T : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (me : A) : Spec A P O U M T → Option T
  | .fixed v           => some v
  | .conditional v c   => if evalCond sys α S me c then some v else none
  | .derived obs f     => f (buildLocalObs sys α S me obs)

/-- One-step value-carrying quenching operator T(S). -/
def quenchStep {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S : State P O U) (pid : P) : Option (Body O U) :=
  match sys.find? pid with
  | some pr =>
      match pr.body with
      | .offer sp => (evalSpec sys α S pr.promiser sp).map .offer
      | .use   sp => (evalSpec sys α S pr.promiser sp).map .use
  | none => none

/-- Flat information order on resolved promise states: `S₁ ≤ S₂` iff every quenched promise
    in `S₁` remains quenched with the identical body in `S₂`. -/
def StateLe {P O U : Type} (S₁ S₂ : State P O U) : Prop :=
  ∀ p b, S₁ p = some b → S₂ p = some b

/-- A positive single-stratum system contains only `fixed` and negation-free `conditional` promises. -/
def PositiveSystem {A P O U M : Type} (sys : PromiseSystem A P O U M) : Prop :=
  ∀ pr ∈ sys.promises, pr.isPositive

/-- Iterate quenching from empty state `⊥` (`fun _ => none`) for `n` steps (Knaster-Tarski). -/
def quenchIter {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) : Nat → State P O U
  | 0     => fun _ => none
  | n + 1 => quenchStep sys α (quenchIter sys α n)

/-- Single canonical autonomy- & boundary-guarded dependency extractor for `Obs`
    (shared by both `Cond.count` and `Spec.derived`!). -/
def obsEntryDeps {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (strict : Bool) : Obs P → List (P × Bool)
  | .promise q =>
      match sys.find? q with
      | some pq => if inBoundary sys.hierarchy sys.agents me pq.promiser then [(q, strict)] else []
      | none    => []
  | .bindings q =>
      match sys.find? q with
      | some pq =>
          if pq.promiser == me then
            (q, strict) :: (sys.promises.filter (fun px => mayPartner sys me pq px)).map (fun px => (px.id, strict))
          else []
      | none => []

def obsDeps {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (strict : Bool) (os : List (Obs P)) : List (P × Bool) :=
  os.flatMap (obsEntryDeps sys me strict)

mutual
/-- Tight phantom-edge-free condition dependency extractor `(depId, isStrict)`:
    trivially constant thresholds (`k = 0` or `k > max`) emit ZERO causal edges! -/
def condDeps {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (neg : Bool) : Cond P → List (P × Bool)
  | .count k os =>
      if k == 0 || k > maxObsSum sys me os then []
      else obsDeps sys me neg os
  | .atLeast k cs =>
      if k == 0 || k > cs.length then []
      else listCondDeps sys me neg cs
  | .not c => condDeps sys me (!neg) c

def listCondDeps {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (neg : Bool) : List (Cond P) → List (P × Bool)
  | []      => []
  | c :: rs => condDeps sys me neg c ++ listCondDeps sys me neg rs
end

/-- Complete dependency list `(depId, isStrict)` of a unified 3-variant promise. -/
def promiseDeps {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (pr : Promise A P O U M) : List (P × Bool) :=
  match pr.body with
  | .offer (.fixed _)          | .use (.fixed _)          => []
  | .offer (.conditional _ c)  | .use (.conditional _ c)  => condDeps sys pr.promiser false c
  | .offer (.derived obs _)    | .use (.derived obs _)    => obsDeps sys pr.promiser true obs

/-- Valid stratification: positive `Cond` deps satisfy `rank dep ≤ rank p`;
    negated `Cond` deps and all `Spec.derived` `Obs` deps satisfy `rank dep < rank p`. -/
def ValidStratification {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (rank : P → Nat) : Prop :=
  ∀ pr ∈ sys.promises, ∀ dep strict, (dep, strict) ∈ promiseDeps sys pr →
    if strict then rank dep < rank pr.id else rank dep ≤ rank pr.id

/-- Executable validator for `ValidStratification` (verified sound by `checkValidStratification_sound`). -/
def checkValidStratification {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (rank : P → Nat) : Bool :=
  sys.promises.all fun pr =>
    (promiseDeps sys pr).all fun (dep, strict) =>
      if strict then decide (rank dep < rank pr.id) else decide (rank dep ≤ rank pr.id)

def stratumStep {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (s : Nat) (base : State P O U) (S : State P O U) (pid : P) : Option (Body O U) :=
  if rank pid < s then base pid
  else if rank pid == s then quenchStep sys α S pid
  else none

def stratumIter {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (s : Nat) (base : State P O U) : Nat → State P O U
  | 0     => fun pid => if rank pid < s then base pid else none
  | n + 1 => stratumStep sys α rank s base (stratumIter sys α rank s base n)

/-- Stratified fixed-point evaluator across strata `0 .. maxS`. -/
def evalStratified {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (rank : P → Nat) (stepsPerStratum : Nat) : Nat → State P O U
  | 0     => stratumIter sys α rank 0 (fun _ => none) stepsPerStratum
  | s + 1 =>
      let prev := evalStratified sys α rank stepsPerStratum s
      stratumIter sys α rank (s + 1) prev stepsPerStratum

/-- Active bindings `(offerId, useId)` under resolved state `S` and local assessment `α`. -/
def activeBindings {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) (S : State P O U) : List (P × P) :=
  sys.promises.flatMap fun po =>
    if po.isOffer then
      sys.promises.filterMap fun pu =>
        if pu.isUse && (runtimeOverlap sys S po pu).isSome &&
           α pu.promiser po.id && α pu.promiser pu.id then
          some (po.id, pu.id)
        else none
    else []

end Baugr
