/-
  Baugr.Thm.Quenching — Knaster-Tarski Quenching, Cycle Rejection, Tight Locality &
  Polarity Monotonicity over Unified 2-Atom `Obs`, Flat Counting `Cond` & 3-Variant `Spec`
-/
import Baugr.Promise

namespace Baugr

-- ----------------------------------------------------------------------------
-- Counting, list congruence & lookup utilities
-- ----------------------------------------------------------------------------

theorem countP_mono {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    countP p xs ≤ countP q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countP]
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx : (if p x then 1 else 0) ≤ (if q x then 1 else 0) := by
      cases hp : p x with
      | false => simp
      | true => simp [h x List.mem_cons_self hp]
    exact Nat.add_le_add hx hxs

theorem countP_congr {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) : countP p xs = countP q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem countP_append_singleton {α : Type} (p : α → Bool) (xs : List α) (extra : α) :
    countP p (xs ++ [extra]) = countP p xs + (if p extra then 1 else 0) := by
  induction xs with
  | nil => simp [countP]
  | cons x xs ih => simp [countP, ih, Nat.add_assoc]

theorem countP_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countP p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countP, List.length_cons]
    cases p x <;> simp <;> omega

theorem countP_eq_imp_all_eq {α : Type} (p q : α → Bool) (xs : List α)
    (hle : ∀ x ∈ xs, p x = true → q x = true)
    (heq : countP p xs = countP q xs) :
    ∀ x ∈ xs, p x = q x := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    simp only [countP] at heq
    have hxs_le := countP_mono p q xs (fun y hy => hle y (List.mem_cons_of_mem x hy))
    have hx_le : (if p x then 1 else 0) ≤ (if q x then 1 else 0) := by
      cases hp : p x with
      | false => simp
      | true => simp [hle x List.mem_cons_self hp]
    have hx_eq : (if p x then 1 else 0) = (if q x then 1 else 0) := by omega
    have hxs_eq : countP p xs = countP q xs := by omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · cases hp : p y <;> cases hq : q y <;> simp_all
    · exact ih (fun z hz => hle z (List.mem_cons_of_mem x hz)) hxs_eq y hmem

theorem list_filterMap_congr {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases g x <;> simp [hxs]

theorem list_flatMap_congr {α β : Type} (f g : α → List β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
               ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ dedupList xs → x ∈ xs
  | [], h => by simp [dedupList] at h
  | y :: ys, h => by
    simp only [dedupList, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨hmem, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_dedupList hmem)

theorem find?_id_eq {A P O U M : Type} [DecidableEq P]
    {sys : PromiseSystem A P O U M} {pid : P} {pr : Promise A P O U M}
    (h : sys.find? pid = some pr) : pr.id = pid := by
  have hbeq := List.find?_some (p := fun y : Promise A P O U M => y.id == pid) h
  exact eq_of_beq hbeq

theorem find?_isSome_of_mem {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (pr : Promise A P O U M) (hmem : pr ∈ sys.promises) :
    ∃ x, sys.find? pr.id = some x := by
  cases h : sys.promises.find? (fun y => y.id == pr.id) with
  | some x => exact ⟨x, h⟩
  | none =>
    have hfalse := List.find?_eq_none.mp h pr hmem
    simp at hfalse

theorem find?_eq_some_of_unique {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys)
    (pr : Promise A P O U M) (hmem : pr ∈ sys.promises) :
    sys.find? pr.id = some pr := by
  obtain ⟨x, hx⟩ := find?_isSome_of_mem sys pr hmem
  have hx_mem : x ∈ sys.promises := List.mem_of_find?_eq_some hx
  have hx_id : x.id = pr.id := find?_id_eq hx
  have hEq : x = pr := huniq x hx_mem pr hmem hx_id
  subst hEq
  exact hx

-- ----------------------------------------------------------------------------
-- Flat state order, runtimeOverlap & partnerOverlap helpers
-- ----------------------------------------------------------------------------

theorem StateLe_isSome {P O U : Type} {S₁ S₂ : State P O U}
    (hle : StateLe S₁ S₂) (p : P) (h : (S₁ p).isSome = true) :
    (S₂ p).isSome = true := by
  cases h1 : S₁ p with
  | none => simp [h1] at h
  | some b =>
    have h2 := hle p b h1
    simp [h2]

theorem StateLe_eq_of_isSome_eq {P O U : Type} {S₁ S₂ : State P O U}
    (hle : StateLe S₁ S₂) (p : P) (heq : (S₁ p).isSome = (S₂ p).isSome) :
    S₁ p = S₂ p := by
  cases h1 : S₁ p with
  | none =>
    cases h2 : S₂ p with
    | none => rfl
    | some _ => simp [h1, h2] at heq
  | some b =>
    exact (hle p b h1).symm

theorem runtimeOverlap_isSome_imp_mayBind {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (S : State P O U) (po pu : Promise A P O U M)
    (h : (runtimeOverlap sys S po pu).isSome = true) :
    mayBind sys po pu = true := by
  simp only [runtimeOverlap] at h
  cases hmb : mayBind sys po pu with
  | false => simp [hmb] at h
  | true => rfl

theorem partnerOverlap_isSome_imp_mayPartner {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (S : State P O U) (me : A)
    (pq px : Promise A P O U M)
    (h : (partnerOverlap sys S me pq px).isSome = true) :
    mayPartner sys me pq px = true := by
  simp only [partnerOverlap] at h
  cases hmp : mayPartner sys me pq px with
  | false => simp [hmp] at h
  | true => rfl

theorem partnerOverlap_eq_of_eq {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (S₁ S₂ : State P O U) (me : A)
    (pq px : Promise A P O U M)
    (hq : S₁ pq.id = S₂ pq.id) (hx : S₁ px.id = S₂ px.id) :
    partnerOverlap sys S₁ me pq px = partnerOverlap sys S₂ me pq px := by
  simp [partnerOverlap, runtimeOverlap, hq, hx]

-- ----------------------------------------------------------------------------
-- Exact static cardinality upper bounds (justifies zero phantom causal edges!)
-- ----------------------------------------------------------------------------

theorem evalObsCount_le_max {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) (S : State P O U) (me : A) (o : Obs P) :
    evalObsCount sys α S me o ≤ maxObsCount sys me o := by
  cases o with
  | promise q =>
    simp only [evalObsCount, maxObsCount]
    cases sys.find? q with
    | none => exact Nat.le_refl 0
    | some pq =>
      cases hbd : inBoundary sys.hierarchy sys.agents me pq.promiser with
      | false => simp [hbd]
      | true => simp only [hbd, Bool.true_and, ↓reduceIte]; split <;> omega
  | bindings q =>
    simp only [evalObsCount, maxObsCount]
    cases sys.find? q with
    | none => exact Nat.le_refl 0
    | some pq =>
      cases hown : (pq.promiser == me) with
      | false => simp [hown]
      | true =>
        simp only [hown, Bool.true_and, ↓reduceIte]
        split
        · exact countP_mono _ _ sys.promises (fun px _ h => by
            simp only [Bool.and_eq_true] at h
            exact partnerOverlap_isSome_imp_mayPartner sys S me pq px h.1)
        · exact Nat.zero_le _

theorem evalObsSum_le_max {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) (S : State P O U) (me : A)
    (os : List (Obs P)) :
    evalObsSum sys α S me os ≤ maxObsSum sys me os := by
  induction os with
  | nil => exact Nat.le_refl 0
  | cons o os ih =>
    simp only [evalObsSum, maxObsSum]
    exact Nat.add_le_add (evalObsCount_le_max sys α S me o) ih

theorem countSat_le_length {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) (S : State P O U) (me : A)
    (cs : List (Cond P)) :
    countSat sys α S me cs ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rs ih =>
    simp only [countSat, List.length_cons]
    cases evalCond sys α S me c <;> simp <;> omega

-- ----------------------------------------------------------------------------
-- Polarity-indexed dependency lemmas & tight local evaluation congruence
-- ----------------------------------------------------------------------------

theorem obsEntryDeps_snd_eq {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (strict : Bool) (o : Obs P) (d : P) (b : Bool)
    (h : (d, b) ∈ obsEntryDeps sys me strict o) : b = strict := by
  cases o with
  | promise q =>
    simp only [obsEntryDeps] at h
    cases hfq : sys.find? q <;> simp [hfq] at h
    exact h.2.2
  | bindings q =>
    simp only [obsEntryDeps] at h
    cases hfq : sys.find? q <;> simp [hfq] at h
    rcases h.2 with ⟨_, hb⟩ | ⟨_, _, _, hb⟩
    · exact hb
    · exact hb.symm

theorem obsDeps_snd_eq {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (strict : Bool) (os : List (Obs P)) (d : P) (b : Bool)
    (h : (d, b) ∈ obsDeps sys me strict os) : b = strict := by
  simp only [obsDeps, List.mem_flatMap] at h
  obtain ⟨o, _, ho⟩ := h
  exact obsEntryDeps_snd_eq sys me strict o d b ho

theorem obsEntryDeps_neg_flip {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (b : Bool) (d : P) (o : Obs P) :
    (∃ n, (d, n) ∈ obsEntryDeps sys me b o) ↔ (∃ n, (d, n) ∈ obsEntryDeps sys me (!b) o) := by
  cases o with
  | promise q =>
    simp only [obsEntryDeps]
    cases sys.find? q with
    | none => simp
    | some pq =>
      cases h : inBoundary sys.hierarchy sys.agents me pq.promiser with
      | false => simp [h]
      | true =>
        simp only [h, ↓reduceIte]
        constructor <;> (rintro ⟨n, hm⟩; refine ⟨!n, ?_⟩; simp_all)
  | bindings q =>
    simp only [obsEntryDeps]
    cases sys.find? q with
    | none => simp
    | some pq =>
      cases h : (pq.promiser == me) with
      | false => simp [h]
      | true =>
        simp only [h, ↓reduceIte]
        constructor <;> (rintro ⟨n, hm⟩; refine ⟨!n, ?_⟩; simp_all)

theorem obsDeps_neg_flip {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (b : Bool) (d : P) (os : List (Obs P)) :
    (∃ n, (d, n) ∈ obsDeps sys me b os) ↔ (∃ n, (d, n) ∈ obsDeps sys me (!b) os) := by
  simp only [obsDeps, List.mem_flatMap]
  constructor
  · rintro ⟨n, o, ho, hdep⟩
    obtain ⟨m, hm⟩ := (obsEntryDeps_neg_flip sys me b d o).mp ⟨n, hdep⟩
    exact ⟨m, o, ho, hm⟩
  · rintro ⟨n, o, ho, hdep⟩
    obtain ⟨m, hm⟩ := (obsEntryDeps_neg_flip sys me b d o).mpr ⟨n, hdep⟩
    exact ⟨m, o, ho, hm⟩

mutual
theorem condDeps_neg_flip {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (b : Bool) (d : P) :
    ∀ (c : Cond P),
    (∃ n, (d, n) ∈ condDeps sys me b c) ↔ (∃ n, (d, n) ∈ condDeps sys me (!b) c)
  | .count k os => by
    simp only [condDeps]
    split
    · simp
    · exact obsDeps_neg_flip sys me b d os
  | .atLeast k cs => by
    simp only [condDeps]
    split
    · simp
    · exact listCondDeps_neg_flip sys me b d cs
  | .not c => by
    simp only [condDeps, Bool.not_not]
    exact (condDeps_neg_flip sys me b d c).symm

theorem listCondDeps_neg_flip {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) (b : Bool) (d : P) :
    ∀ (cs : List (Cond P)),
    (∃ n, (d, n) ∈ listCondDeps sys me b cs) ↔ (∃ n, (d, n) ∈ listCondDeps sys me (!b) cs)
  | [] => by simp [listCondDeps]
  | c :: rs => by
    simp only [listCondDeps, List.mem_append]
    constructor
    · rintro ⟨n, h1 | h2⟩
      · obtain ⟨m, hm⟩ := (condDeps_neg_flip sys me b d c).mp ⟨n, h1⟩; exact ⟨m, Or.inl hm⟩
      · obtain ⟨m, hm⟩ := (listCondDeps_neg_flip sys me b d rs).mp ⟨n, h2⟩; exact ⟨m, Or.inr hm⟩
    · rintro ⟨n, h1 | h2⟩
      · obtain ⟨m, hm⟩ := (condDeps_neg_flip sys me b d c).mpr ⟨n, h1⟩; exact ⟨m, Or.inl hm⟩
      · obtain ⟨m, hm⟩ := (listCondDeps_neg_flip sys me b d rs).mpr ⟨n, h2⟩; exact ⟨m, Or.inr hm⟩
end

theorem evalObsCount_local {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) (strict : Bool) (o : Obs P)
    (hagree : ∀ d n, (d, n) ∈ obsEntryDeps sys me strict o → (∃ x, sys.find? d = some x) →
      S₁ d = S₂ d ∧ α₁ me d = α₂ me d) :
    evalObsCount sys α₁ S₁ me o = evalObsCount sys α₂ S₂ me o := by
  cases o with
  | promise q =>
    simp only [evalObsCount]
    cases hfq : sys.find? q with
    | none => rfl
    | some pq =>
      cases hbd : inBoundary sys.hierarchy sys.agents me pq.promiser with
      | false => simp [hbd]
      | true =>
        have hq := hagree q strict (by simp [obsEntryDeps, hfq, hbd]) ⟨pq, hfq⟩
        simp [hbd, hq.1, hq.2]
  | bindings q =>
    simp only [evalObsCount]
    cases hfq : sys.find? q with
    | none => rfl
    | some pq =>
      cases hown : (pq.promiser == me) with
      | false => simp [hown]
      | true =>
        have hq := hagree q strict (by simp [obsEntryDeps, hfq, hown]) ⟨pq, hfq⟩
        have hidq : pq.id = q := find?_id_eq hfq
        simp only [hown, Bool.true_and, hq.1, hq.2]
        split
        · apply countP_congr
          intro px hpx_mem
          cases hmp : mayPartner sys me pq px with
          | false => simp [partnerOverlap, hmp]
          | true =>
            have hdep : (px.id, strict) ∈ obsEntryDeps sys me strict (.bindings q) := by
              simp only [obsEntryDeps, hfq, hown, ↓reduceIte, List.mem_cons, List.mem_map, List.mem_filter]
              right; exact ⟨px, ⟨hpx_mem, hmp⟩, rfl⟩
            have hpx := hagree px.id strict hdep (find?_isSome_of_mem sys px hpx_mem)
            have hov := partnerOverlap_eq_of_eq sys S₁ S₂ me pq px (by rw [hidq]; exact hq.1) hpx.1
            simp [hov, hpx.2]
        · rfl

theorem evalObsSum_local {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) (strict : Bool) (os : List (Obs P))
    (hagree : ∀ d n, (d, n) ∈ obsDeps sys me strict os → (∃ x, sys.find? d = some x) →
      S₁ d = S₂ d ∧ α₁ me d = α₂ me d) :
    evalObsSum sys α₁ S₁ me os = evalObsSum sys α₂ S₂ me os := by
  induction os with
  | nil => rfl
  | cons o rs ih =>
    simp only [evalObsSum]
    have h1 := evalObsCount_local sys α₁ α₂ S₁ S₂ me strict o
      (fun d n hdn hex => hagree d n (List.mem_flatMap.mpr ⟨o, List.mem_cons_self, hdn⟩) hex)
    have h2 := ih (fun d n hdn hex => by
      simp only [obsDeps, List.mem_flatMap] at hdn
      obtain ⟨o', ho', hdep⟩ := hdn
      exact hagree d n (List.mem_flatMap.mpr ⟨o', List.mem_cons_of_mem o ho', hdep⟩) hex)
    rw [h1, h2]

mutual
theorem evalCond_local {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) :
    ∀ (c : Cond P),
      (∀ d n, (d, n) ∈ condDeps sys me false c → (∃ x, sys.find? d = some x) →
        S₁ d = S₂ d ∧ α₁ me d = α₂ me d) →
      evalCond sys α₁ S₁ me c = evalCond sys α₂ S₂ me c
  | .count k os, hagree => by
    simp only [evalCond]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases hbig : k > maxObsSum sys me os
      · have h1 := evalObsSum_le_max sys α₁ S₁ me os
        have h2 := evalObsSum_le_max sys α₂ S₂ me os
        have hf1 : ¬(evalObsSum sys α₁ S₁ me os ≥ k) := by omega
        have hf2 : ¬(evalObsSum sys α₂ S₂ me os ≥ k) := by omega
        simp [hf1, hf2]
      · have hcond : (k == 0 || decide (k > maxObsSum sys me os)) = false := by simp [h0, hbig]
        have hsub : ∀ d n, (d, n) ∈ obsDeps sys me false os → (∃ x, sys.find? d = some x) →
            S₁ d = S₂ d ∧ α₁ me d = α₂ me d := by
          intro d n hdn hex; apply hagree d n; simp [condDeps, hcond, hdn]; exact hex
        rw [evalObsSum_local sys α₁ α₂ S₁ S₂ me false os hsub]
  | .atLeast k cs, hagree => by
    simp only [evalCond]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases hbig : k > cs.length
      · have h1 := countSat_le_length sys α₁ S₁ me cs
        have h2 := countSat_le_length sys α₂ S₂ me cs
        have hf1 : ¬(countSat sys α₁ S₁ me cs ≥ k) := by omega
        have hf2 : ¬(countSat sys α₂ S₂ me cs ≥ k) := by omega
        simp [hf1, hf2]
      · have hcond : (k == 0 || decide (k > cs.length)) = false := by simp [h0, hbig]
        have hsub : ∀ d n, (d, n) ∈ listCondDeps sys me false cs → (∃ x, sys.find? d = some x) →
            S₁ d = S₂ d ∧ α₁ me d = α₂ me d := by
          intro d n hdn hex; apply hagree d n; simp [condDeps, hcond, hdn]; exact hex
        rw [countSat_local sys α₁ α₂ S₁ S₂ me cs hsub]
  | .not c, hagree => by
    simp only [evalCond]
    have hsub : ∀ d n, (d, n) ∈ condDeps sys me false c → (∃ x, sys.find? d = some x) →
        S₁ d = S₂ d ∧ α₁ me d = α₂ me d := by
      intro d n hdn hex
      obtain ⟨m, hm⟩ := (condDeps_neg_flip sys me false d c).mp ⟨n, hdn⟩
      exact hagree d m hm hex
    rw [evalCond_local sys α₁ α₂ S₁ S₂ me c hsub]

theorem countSat_local {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) :
    ∀ (cs : List (Cond P)),
      (∀ d n, (d, n) ∈ listCondDeps sys me false cs → (∃ x, sys.find? d = some x) →
        S₁ d = S₂ d ∧ α₁ me d = α₂ me d) →
      countSat sys α₁ S₁ me cs = countSat sys α₂ S₂ me cs
  | [], _ => rfl
  | c :: rs, hagree => by
    simp only [countSat]
    have h1 := evalCond_local sys α₁ α₂ S₁ S₂ me c
      (fun d n hdn hex => hagree d n (List.mem_append_left _ hdn) hex)
    have h2 := countSat_local sys α₁ α₂ S₁ S₂ me rs
      (fun d n hdn hex => hagree d n (List.mem_append_right _ hdn) hex)
    rw [h1, h2]
end

theorem buildLocalObs_local {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) (obs : List (Obs P))
    (hagree : ∀ d n, (d, n) ∈ obsDeps sys me true obs → (∃ x, sys.find? d = some x) →
      S₁ d = S₂ d ∧ α₁ me d = α₂ me d) :
    buildLocalObs sys α₁ S₁ me obs = buildLocalObs sys α₂ S₂ me obs := by
  have hmem_obs : ∀ o ∈ dedupList obs, ∀ d n, (d, n) ∈ obsEntryDeps sys me true o →
      (∃ x, sys.find? d = some x) → S₁ d = S₂ d ∧ α₁ me d = α₂ me d := by
    intro o ho d n hdn hex
    exact hagree d n (List.mem_flatMap.mpr ⟨o, mem_dedupList ho, hdn⟩) hex
  simp only [buildLocalObs]
  congr 1
  · apply list_filterMap_congr
    intro o ho
    cases o with
    | promise q =>
      cases hfq : sys.find? q with
      | none => simp [hfq]
      | some pq =>
        cases hbd : inBoundary sys.hierarchy sys.agents me pq.promiser with
        | false =>
          cases h1 : S₁ q <;> cases h2 : S₂ q <;> simp [hfq, h1, h2, hbd]
        | true =>
          have hq := hmem_obs _ ho q true (by simp [obsEntryDeps, hfq, hbd]) ⟨pq, hfq⟩
          simp [hfq, hq.1, hq.2]
    | bindings _ => rfl
  · apply list_flatMap_congr
    intro o ho
    cases o with
    | promise _ => rfl
    | bindings q =>
      cases hfq : sys.find? q with
      | none => simp [hfq]
      | some pq =>
        cases hown : (pq.promiser == me) with
        | false =>
          cases h1 : S₁ q <;> cases h2 : S₂ q <;> simp [hfq, h1, h2, hown]
        | true =>
          have hq := hmem_obs _ ho q true (by simp [obsEntryDeps, hfq, hown]) ⟨pq, hfq⟩
          have hidq : pq.id = q := find?_id_eq hfq
          simp only [hfq, hq.1, hq.2]
          cases S₂ q with
          | none => simp
          | some _ =>
            dsimp only
            split
            · apply list_filterMap_congr
              intro px hpx_mem
              cases hmp : mayPartner sys me pq px with
              | false => simp [partnerOverlap, hmp]
              | true =>
                have hdep : (px.id, true) ∈ obsEntryDeps sys me true (.bindings q) := by
                  simp only [obsEntryDeps, hfq, hown, ↓reduceIte, List.mem_cons, List.mem_map, List.mem_filter]
                  right; exact ⟨px, ⟨hpx_mem, hmp⟩, rfl⟩
                have hpx := hmem_obs _ ho px.id true hdep (find?_isSome_of_mem sys px hpx_mem)
                have hov := partnerOverlap_eq_of_eq sys S₁ S₂ me pq px (by rw [hidq]; exact hq.1) hpx.1
                simp [hov, hpx.1, hpx.2]
            · rfl

theorem quenchStep_local {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (S₁ S₂ : State P O U) (pr : Promise A P O U M) (hfind : sys.find? pr.id = some pr)
    (hagree : ∀ d strict, (d, strict) ∈ promiseDeps sys pr → (∃ x, sys.find? d = some x) →
      S₁ d = S₂ d ∧ α₁ pr.promiser d = α₂ pr.promiser d) :
    quenchStep sys α₁ S₁ pr.id = quenchStep sys α₂ S₂ pr.id := by
  simp only [quenchStep, hfind]
  cases hbody : pr.body with
  | offer sp =>
    cases sp with
    | fixed _ => rfl
    | conditional _ c =>
      simp only [evalSpec]
      simp only [promiseDeps, hbody] at hagree
      rw [evalCond_local sys α₁ α₂ S₁ S₂ pr.promiser c hagree]
    | derived obs f =>
      simp only [evalSpec]
      simp only [promiseDeps, hbody] at hagree
      rw [buildLocalObs_local sys α₁ α₂ S₁ S₂ pr.promiser obs hagree]
  | use sp =>
    cases sp with
    | fixed _ => rfl
    | conditional _ c =>
      simp only [evalSpec]
      simp only [promiseDeps, hbody] at hagree
      rw [evalCond_local sys α₁ α₂ S₁ S₂ pr.promiser c hagree]
    | derived obs f =>
      simp only [evalSpec]
      simp only [promiseDeps, hbody] at hagree
      rw [buildLocalObs_local sys α₁ α₂ S₁ S₂ pr.promiser obs hagree]

theorem quenchStep_ext_promises {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) (S₁ S₂ : State P O U)
    (heq : ∀ pr ∈ sys.promises, S₁ pr.id = S₂ pr.id) :
    quenchStep sys α S₁ = quenchStep sys α S₂ := by
  funext pid
  cases hfind : sys.find? pid with
  | none => simp [quenchStep, hfind]
  | some pr =>
    have hid : pr.id = pid := find?_id_eq hfind
    rw [← hid]
    apply quenchStep_local sys α α S₁ S₂ pr (by rw [hid]; exact hfind)
    intro d _ _ ⟨x, hx⟩
    have hx_mem : x ∈ sys.promises := List.mem_of_find?_eq_some hx
    have hx_id : x.id = d := find?_id_eq hx
    rw [← hx_id]
    exact ⟨heq x hx_mem, rfl⟩

-- ----------------------------------------------------------------------------
-- Polarity-indexed monotonicity (handles arbitrary nested `Not` & multi-channel sums!)
-- ----------------------------------------------------------------------------

/-- Order on `Option (Body O U)` indexed by negation parity (`false` = monotone, `true` = antitone). -/
def StateLePol {O U : Type} (neg : Bool) (a b : Option (Body O U)) : Prop :=
  if neg then (∀ x, b = some x → a = some x) else (∀ x, a = some x → b = some x)

def BoolLePol (neg : Bool) (a b : Bool) : Prop :=
  if neg then (b = true → a = true) else (a = true → b = true)

theorem BoolLePol_not (neg a b : Bool) (h : BoolLePol (!neg) a b) :
    BoolLePol neg (!a) (!b) := by
  cases neg <;> cases a <;> cases b <;> simp_all [BoolLePol]

theorem evalObsCount_mono_pol {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) (neg : Bool) (o : Obs P)
    (hdep : ∀ d b, (d, b) ∈ obsEntryDeps sys me neg o → StateLePol b (S₁ d) (S₂ d)) :
    if neg then evalObsCount sys α S₂ me o ≤ evalObsCount sys α S₁ me o
    else evalObsCount sys α S₁ me o ≤ evalObsCount sys α S₂ me o := by
  have helper : ∀ (Sa Sb : State P O U),
      (∀ d b, (d, b) ∈ obsEntryDeps sys me neg o → ∀ v, Sa d = some v → Sb d = some v) →
      evalObsCount sys α Sa me o ≤ evalObsCount sys α Sb me o := by
    intro Sa Sb hle
    cases o with
    | promise q =>
      simp only [evalObsCount]
      cases hfq : sys.find? q with
      | none => exact Nat.le_refl 0
      | some pq =>
        cases hbd : inBoundary sys.hierarchy sys.agents me pq.promiser with
        | false => simp [hbd]
        | true =>
          have hmem : (q, neg) ∈ obsEntryDeps sys me neg (.promise q) := by simp [obsEntryDeps, hfq, hbd]
          cases hSa : Sa q with
          | none => simp [hbd]
          | some v =>
            have hSb := hle q neg hmem v hSa
            simp [hbd, hSb]
    | bindings q =>
      simp only [evalObsCount]
      cases hfq : sys.find? q with
      | none => exact Nat.le_refl 0
      | some pq =>
        cases hown : (pq.promiser == me) with
        | false => simp [hown]
        | true =>
          have hmemq : (q, neg) ∈ obsEntryDeps sys me neg (.bindings q) := by simp [obsEntryDeps, hfq, hown]
          have hidq : pq.id = q := find?_id_eq hfq
          cases hSa : Sa q with
          | none => simp [hown]
          | some vq =>
            have hSb := hle q neg hmemq vq hSa
            simp only [hown, Bool.true_and, Option.isSome_some, hSb]
            split
            · apply countP_mono
              intro px hpx_mem hact
              simp only [Bool.and_eq_true] at hact ⊢
              refine ⟨?_, hact.2⟩
              have hmp := partnerOverlap_isSome_imp_mayPartner sys Sa me pq px hact.1
              have hmemx : (px.id, neg) ∈ obsEntryDeps sys me neg (.bindings q) := by
                simp only [obsEntryDeps, hfq, hown, ↓reduceIte, List.mem_cons, List.mem_map, List.mem_filter]
                right; exact ⟨px, ⟨hpx_mem, hmp⟩, rfl⟩
              simp only [partnerOverlap, hmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hact ⊢
              cases hio : pq.isOffer with
              | true =>
                simp only [hio, ↓reduceIte, runtimeOverlap] at hact ⊢
                cases hmb : mayBind sys pq px with
                | false => simp [hmb] at hact
                | true =>
                  simp only [hmb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidq, hSa, hSb] at hact ⊢
                  cases hSx : Sa px.id with
                  | none => cases vq <;> simp [hSx] at hact
                  | some vx =>
                    have hSbx := hle px.id neg hmemx vx hSx
                    rw [hSx] at hact; rw [hSbx]; exact hact.1
              | false =>
                simp only [hio, Bool.false_eq_true, ↓reduceIte, runtimeOverlap] at hact ⊢
                cases hmb : mayBind sys px pq with
                | false => simp [hmb] at hact
                | true =>
                  simp only [hmb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidq, hSa, hSb] at hact ⊢
                  cases hSx : Sa px.id with
                  | none => simp [hSx] at hact
                  | some vx =>
                    have hSbx := hle px.id neg hmemx vx hSx
                    rw [hSx] at hact; rw [hSbx]; exact hact.1
            · exact Nat.zero_le _
  cases neg with
  | false =>
    exact helper S₁ S₂ (fun d b hd => by
      have hb := obsEntryDeps_snd_eq sys me false o d b hd
      subst hb; exact hdep d false hd)
  | true =>
    exact helper S₂ S₁ (fun d b hd => by
      have hb := obsEntryDeps_snd_eq sys me true o d b hd
      subst hb; exact hdep d true hd)

theorem evalObsSum_mono_pol {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) (neg : Bool) (os : List (Obs P))
    (hdep : ∀ d b, (d, b) ∈ obsDeps sys me neg os → StateLePol b (S₁ d) (S₂ d)) :
    if neg then evalObsSum sys α S₂ me os ≤ evalObsSum sys α S₁ me os
    else evalObsSum sys α S₁ me os ≤ evalObsSum sys α S₂ me os := by
  induction os with
  | nil => cases neg <;> exact Nat.le_refl 0
  | cons o rs ih =>
    have h1 := evalObsCount_mono_pol sys α S₁ S₂ me neg o
      (fun d b h => hdep d b (List.mem_flatMap.mpr ⟨o, List.mem_cons_self, h⟩))
    have h2 := ih (fun d b h => by
      simp only [obsDeps, List.mem_flatMap] at h
      obtain ⟨o', ho', h'⟩ := h
      exact hdep d b (List.mem_flatMap.mpr ⟨o', List.mem_cons_of_mem o ho', h'⟩))
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalObsSum] at h1 h2 ⊢ <;> omega

mutual
/-- Polarity-indexed monotonicity of `evalCond` under arbitrary nested `Not` and multi-channel sums. -/
theorem evalCond_mono_pol {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) :
    ∀ (neg : Bool) (c : Cond P),
      (∀ d b, (d, b) ∈ condDeps sys me neg c → StateLePol b (S₁ d) (S₂ d)) →
      BoolLePol neg (evalCond sys α S₁ me c) (evalCond sys α S₂ me c)
  | neg, .count k os, hdep => by
    by_cases h0 : k = 0
    · subst h0; cases neg <;> simp [BoolLePol, evalCond]
    · by_cases hbig : k > maxObsSum sys me os
      · have h1 := evalObsSum_le_max sys α S₁ me os
        have h2 := evalObsSum_le_max sys α S₂ me os
        cases neg <;> simp [BoolLePol, evalCond] <;> omega
      · have hcond : (k == 0 || decide (k > maxObsSum sys me os)) = false := by simp [h0, hbig]
        have hsum := evalObsSum_mono_pol sys α S₁ S₂ me neg os (fun d b hd => by
          apply hdep d b; simp [condDeps, hcond, hd])
        cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, BoolLePol, evalCond, decide_eq_true_eq] at hsum ⊢ <;> omega
  | neg, .atLeast k cs, hdep => by
    by_cases h0 : k = 0
    · subst h0; cases neg <;> simp [BoolLePol, evalCond]
    · by_cases hbig : k > cs.length
      · have h1 := countSat_le_length sys α S₁ me cs
        have h2 := countSat_le_length sys α S₂ me cs
        cases neg <;> simp [BoolLePol, evalCond] <;> omega
      · have hcond : (k == 0 || decide (k > cs.length)) = false := by simp [h0, hbig]
        have hcs := countSat_mono_pol sys α S₁ S₂ me neg cs (fun d b hd => by
          apply hdep d b; simp [condDeps, hcond, hd])
        cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, BoolLePol, evalCond, decide_eq_true_eq] at hcs ⊢ <;> omega
  | neg, .not c, hdep => by
    simp only [evalCond]
    exact BoolLePol_not neg _ _ (evalCond_mono_pol sys α S₁ S₂ me (!neg) c hdep)

theorem countSat_mono_pol {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) :
    ∀ (neg : Bool) (cs : List (Cond P)),
      (∀ d b, (d, b) ∈ listCondDeps sys me neg cs → StateLePol b (S₁ d) (S₂ d)) →
      (if neg then countSat sys α S₂ me cs ≤ countSat sys α S₁ me cs
              else countSat sys α S₁ me cs ≤ countSat sys α S₂ me cs)
  | neg, [], _ => by cases neg <;> exact Nat.le_refl 0
  | neg, c :: rs, hdep => by
    have hc := evalCond_mono_pol sys α S₁ S₂ me neg c
      (fun d b h => hdep d b (List.mem_append_left _ h))
    have hrs := countSat_mono_pol sys α S₁ S₂ me neg rs
      (fun d b h => hdep d b (List.mem_append_right _ h))
    cases neg <;> simp only [BoolLePol, countSat] at hc hrs ⊢
    · have h1 : (if evalCond sys α S₁ me c then 1 else 0) ≤
                (if evalCond sys α S₂ me c then 1 else 0) := by
        cases h : evalCond sys α S₁ me c with
        | false => simp
        | true => simp [hc h]
      exact Nat.add_le_add h1 hrs
    · have h1 : (if evalCond sys α S₂ me c then 1 else 0) ≤
                (if evalCond sys α S₁ me c then 1 else 0) := by
        cases h : evalCond sys α S₂ me c with
        | false => simp
        | true => simp [hc h]
      exact Nat.add_le_add h1 hrs
end

-- ----------------------------------------------------------------------------
-- T1–T3: Positive Knaster-Tarski Quenching & Cycle Rejection
-- ----------------------------------------------------------------------------

mutual
theorem condDeps_positive_only {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) :
    ∀ (c : Cond P), c.isPositive → ∀ d b, (d, b) ∈ condDeps sys me false c → b = false
  | .count k os, _, d, b, h => by
    simp only [condDeps] at h
    split at h
    · simp at h
    · exact obsDeps_snd_eq sys me false os d b h
  | .atLeast k cs, hpos, d, b, h => by
    simp only [condDeps] at h
    split at h
    · simp at h
    · exact listCondDeps_positive_only sys me cs hpos d b h
  | .not _, hpos, _, _, _ => False.elim hpos

theorem listCondDeps_positive_only {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (me : A) :
    ∀ (cs : List (Cond P)), Cond.listPositive cs →
      ∀ d b, (d, b) ∈ listCondDeps sys me false cs → b = false
  | [], _, _, _, h => by simp [listCondDeps] at h
  | c :: rs, ⟨hc, hrs⟩, d, b, h => by
    simp only [listCondDeps, List.mem_append] at h
    rcases h with h1 | h2
    · exact condDeps_positive_only sys me c hc d b h1
    · exact listCondDeps_positive_only sys me rs hrs d b h2
end

/-- T1a: Monotonicity of positive condition evaluation in state `S`. -/
theorem evalCond_mono {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (S₁ S₂ : State P O U) (me : A) (c : Cond P)
    (hpos : c.isPositive) (hsub : StateLe S₁ S₂) :
    evalCond sys α S₁ me c = true → evalCond sys α S₂ me c = true :=
  evalCond_mono_pol sys α S₁ S₂ me false c fun d b h => by
    have hb := condDeps_positive_only sys me c hpos d b h
    subst hb
    exact hsub d

/-- T1a: Monotonicity of one-step quenching operator T(S) on positive systems. -/
theorem quenchStep_mono {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (hpos : PositiveSystem sys)
    (S₁ S₂ : State P O U) (hsub : StateLe S₁ S₂) :
    StateLe (quenchStep sys α S₁) (quenchStep sys α S₂) := by
  intro pid b h
  simp only [quenchStep] at h ⊢
  cases hfind : sys.find? pid with
  | none => simp [hfind] at h
  | some pr =>
    simp only [hfind] at h ⊢
    have hpr := hpos pr (List.mem_of_find?_eq_some hfind)
    cases hbody : pr.body with
    | offer sp =>
      simp only [Promise.isPositive, hbody] at hpr
      simp only [hbody] at h ⊢
      cases sp with
      | fixed v => exact h
      | conditional v c =>
        simp only [evalSpec] at h ⊢
        split at h
        · next hc1 =>
          have hc2 := evalCond_mono sys α S₁ S₂ pr.promiser c hpr hsub hc1
          simp [hc2, h]
        · cases h
      | derived _ _ => exact False.elim hpr
    | use sp =>
      simp only [Promise.isPositive, hbody] at hpr
      simp only [hbody] at h ⊢
      cases sp with
      | fixed v => exact h
      | conditional v c =>
        simp only [evalSpec] at h ⊢
        split at h
        · next hc1 =>
          have hc2 := evalCond_mono sys α S₁ S₂ pr.promiser c hpr hsub hc1
          simp [hc2, h]
        · cases h
      | derived _ _ => exact False.elim hpr

/-- T1b: Knaster-Tarski leastness — every iterate is bounded by any pre-fixed point. -/
theorem quenchIter_le_any_prefixed {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (hpos : PositiveSystem sys)
    (F : State P O U) (hpre : StateLe (quenchStep sys α F) F) (n : Nat) :
    StateLe (quenchIter sys α n) F := by
  induction n with
  | zero => intro _ _ h; simp [quenchIter] at h
  | succ k ih =>
    intro p b hp
    exact hpre p b (quenchStep_mono sys α hpos _ _ ih p b hp)

/-- T1c: Ascending chain property: `quenchIter n ≤ quenchIter (n + 1)`. -/
theorem quenchIter_chain {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (hpos : PositiveSystem sys) (n : Nat) :
    StateLe (quenchIter sys α n) (quenchIter sys α (n + 1)) := by
  induction n with
  | zero => intro _ _ h; simp [quenchIter] at h
  | succ k ih => exact quenchStep_mono sys α hpos _ _ ih

/-- Candidate static body of a positive (`fixed` or `conditional`) promise. -/
def staticBody {A P O U M : Type} (pr : Promise A P O U M) : Option (Body O U) :=
  match pr.body with
  | .offer (.fixed v) | .offer (.conditional v _) => some (.offer v)
  | .use   (.fixed v) | .use   (.conditional v _) => some (.use v)
  | .offer (.derived _ _) | .use (.derived _ _)   => none

/-- T2: Cyclic self-dependent conditionals NEVER quench in the least fixed point. -/
theorem cyclic_conditional_never_quenches {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P)
    (hpos : PositiveSystem sys)
    (C : P → Bool)
    (hclosed : ∀ p, C p = true →
      quenchStep sys α (fun q =>
        if C q then none else match sys.find? q with
          | some pr => staticBody pr
          | none    => none) p = none) :
    ∀ n p, C p = true → quenchIter sys α n p = none := by
  let F : State P O U := fun q =>
    if C q then none else match sys.find? q with
      | some pr => staticBody pr
      | none    => none
  have hpre : StateLe (quenchStep sys α F) F := by
    intro p b hp
    cases hc : C p with
    | true =>
      have hf := hclosed p hc
      rw [hf] at hp
      cases hp
    | false =>
      simp only [F, hc, Bool.false_eq_true, ↓reduceIte]
      simp only [quenchStep] at hp
      cases hfind : sys.find? p with
      | none => simp [hfind] at hp
      | some pr =>
        simp only [hfind] at hp ⊢
        have hpr := hpos pr (List.mem_of_find?_eq_some hfind)
        cases hbody : pr.body with
        | offer sp =>
          simp only [Promise.isPositive, hbody] at hpr
          simp only [hbody, staticBody] at hp ⊢
          cases sp with
          | fixed v => exact hp
          | conditional v c =>
            simp only [evalSpec] at hp
            split at hp
            · exact hp
            · cases hp
          | derived _ _ => exact False.elim hpr
        | use sp =>
          simp only [Promise.isPositive, hbody] at hpr
          simp only [hbody, staticBody] at hp ⊢
          cases sp with
          | fixed v => exact hp
          | conditional v c =>
            simp only [evalSpec] at hp
            split at hp
            · exact hp
            · cases hp
          | derived _ _ => exact False.elim hpr
  intro n p hcp
  cases hq : quenchIter sys α n p with
  | none => rfl
  | some b =>
    have hle := quenchIter_le_any_prefixed sys α hpos F hpre n p b hq
    simp [F, hcp] at hle

/-- T3a: On a single stratum `rank _ = 0`, stratified evaluation is IDENTICAL to Knaster-Tarski `quenchIter`. -/
theorem stratified_agrees_with_positive {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α : Assessment A P) (steps : Nat) :
    evalStratified sys α (fun _ => 0) steps 0 = quenchIter sys α steps := by
  funext pid
  induction steps generalizing pid with
  | zero => simp [evalStratified, stratumIter, quenchIter]
  | succ n ih =>
    simp only [evalStratified, stratumIter, stratumStep, quenchIter,
               Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true]
    have heq : stratumIter sys α (fun _ => 0) 0 (fun _ => none) n = quenchIter sys α n := by
      funext q; exact ih q
    rw [heq]

end Baugr
