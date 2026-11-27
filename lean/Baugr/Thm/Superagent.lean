/-
  Baugr.Thm.Superagent — Opaque-Chamber Equivalence Theorem (T0), Opaque Superagent
  Non-Piercing Encapsulation, Interior Isolation, and the Topological Event-Horizon
  Vertex-Cut Theorem (T7)
-/
import Baugr.Thm.LightCone

namespace Baugr

-- ----------------------------------------------------------------------------
-- T0: O(1) Opaque-Chamber Equivalence Theorem (`noOpaqueWall <-> sameChamberOrBorder`)
-- ----------------------------------------------------------------------------

private theorem isStrictAncAux_mono {A : Type} [DecidableEq A] (h : Hierarchy A) :
    ∀ {m n : Nat} {s a : A}, m ≤ n → isStrictAncAux h m s a = true → isStrictAncAux h n s a = true
  | 0, _, _, _, _, h0 => by simp [isStrictAncAux] at h0
  | m + 1, 0, _, _, hle, _ => by omega
  | m + 1, n + 1, s, a, hle, hm => by
      simp only [isStrictAncAux] at hm ⊢
      cases hp : h.parent a with
      | none => simp [hp] at hm
      | some p =>
        simp only [hp] at hm ⊢
        split at hm
        · next heq => simp [heq]
        · next hne =>
          simp only [hne, ↓reduceIte]
          exact isStrictAncAux_mono h (by omega) hm

private theorem isStrictAncAux_trans {A : Type} [DecidableEq A] (h : Hierarchy A) :
    ∀ {m n : Nat} {x y z : A},
      isStrictAncAux h m x y = true → isStrictAncAux h n y z = true →
      isStrictAncAux h (m + n) x z = true
  | _, 0, _, _, _, _, hyz => by simp [isStrictAncAux] at hyz
  | m, n + 1, x, y, z, hxy, hyz => by
      simp only [isStrictAncAux] at hyz
      cases hp : h.parent z with
      | none => simp [hp] at hyz
      | some p =>
        simp only [hp] at hyz
        have hstep : isStrictAncAux h (m + (n + 1)) x z =
            if p = x then true else isStrictAncAux h (m + n) x p := by
          have : m + (n + 1) = (m + n) + 1 := by omega
          rw [this]; simp [isStrictAncAux, hp]
        rw [hstep]
        split
        · rfl
        · split at hyz
          · next hpy =>
            subst hpy
            exact isStrictAncAux_mono h (by omega) hxy
          · exact isStrictAncAux_trans h hxy hyz

private theorem chamberAux_is_opaque_anc {A : Type} [DecidableEq A] (h : Hierarchy A) :
    ∀ {n : Nat} {a c : A}, chamberAux h n a = some c →
      h.isOpaque c = true ∧ isStrictAncAux h n c a = true
  | 0, _, _, hc => by simp [chamberAux] at hc
  | n + 1, a, c, hc => by
      simp only [chamberAux] at hc
      cases hp : h.parent a with
      | none => simp [hp] at hc
      | some p =>
        simp only [hp] at hc
        cases hop : h.isOpaque p with
        | true =>
          simp only [hop, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨hop, by simp [isStrictAncAux, hp]⟩
        | false =>
          simp only [hop, Bool.false_eq_true, ↓reduceIte] at hc
          obtain ⟨hopc, hanc⟩ := chamberAux_is_opaque_anc h hc
          refine ⟨hopc, ?_⟩
          simp only [isStrictAncAux, hp]
          split
          · rfl
          · exact hanc

private theorem opaque_anc_gives_chamber {A : Type} [DecidableEq A] (h : Hierarchy A) :
    ∀ {n : Nat} {s a : A},
      h.isOpaque s = true → isStrictAncAux h n s a = true →
      ∃ c, chamberAux h n a = some c ∧ (c = s ∨ isStrictAncAux h n s c = true)
  | 0, _, _, _, hanc => by simp [isStrictAncAux] at hanc
  | n + 1, s, a, hops, hanc => by
      simp only [isStrictAncAux] at hanc
      cases hp : h.parent a with
      | none => simp [hp] at hanc
      | some p =>
        simp only [hp] at hanc
        by_cases hps : p = s
        · subst hps
          exact ⟨p, by simp [chamberAux, hp, hops], Or.inl rfl⟩
        · simp only [hps, ↓reduceIte] at hanc
          cases hopp : h.isOpaque p with
          | true =>
            exact ⟨p, by simp [chamberAux, hp, hopp], Or.inr (isStrictAncAux_mono h (by omega) hanc)⟩
          | false =>
            obtain ⟨c, hc, hor⟩ := opaque_anc_gives_chamber h hops hanc
            refine ⟨c, by simp [chamberAux, hp, hopp, hc], ?_⟩
            rcases hor with rfl | hs_c
            · exact Or.inl rfl
            · exact Or.inr (isStrictAncAux_mono h (by omega) hs_c)

private theorem isStrictAncAux_mem {A : Type} [DecidableEq A] {h : Hierarchy A} {agents : List A}
    (hf : ValidForest h agents) :
    ∀ {n : Nat} {s a : A}, a ∈ agents → isStrictAncAux h n s a = true → s ∈ agents
  | 0, _, _, _, hanc => by simp [isStrictAncAux] at hanc
  | n + 1, s, a, ha, hanc => by
      simp only [isStrictAncAux] at hanc
      cases hp : h.parent a with
      | none => simp [hp] at hanc
      | some p =>
        have hp_mem : p ∈ agents := hf.parent_mem a ha p hp
        simp only [hp] at hanc
        by_cases hps : p = s
        · rwa [← hps]
        · simp only [hps, ↓reduceIte] at hanc
          exact isStrictAncAux_mem hf hp_mem hanc

/-- T0 (OPAQUE-CHAMBER THEOREM): On any valid finite forest, `noOpaqueWall` is EXACTLY
    equivalent to the 3-comparison O(1) chamber relation `sameChamberOrBorder`! -/
theorem noOpaqueWall_iff_sameChamberOrBorder {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (hf : ValidForest h agents)
    (a b : A) (ha : a ∈ agents) (hb : b ∈ agents) :
    noOpaqueWall h agents a b = sameChamberOrBorder h agents.length a b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hwall
    simp only [noOpaqueWall, List.all_eq_true] at hwall
    simp only [sameChamberOrBorder, Bool.or_eq_true, beq_iff_eq]
    cases hca : chamberAux h agents.length a with
    | none =>
      cases hcb : chamberAux h agents.length b with
      | none => exact Or.inl (Or.inl rfl)
      | some y =>
        obtain ⟨hopy, hyb⟩ := chamberAux_is_opaque_anc h hcb
        have hy_mem : y ∈ agents := isStrictAncAux_mem hf hb hyb
        have hwy := hwall y hy_mem
        simp only [hopy, ↓reduceIte, hyb, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                   Bool.or_eq_true, decide_eq_true_eq] at hwy
        rcases hwy.2 with rfl | hya
        · exact Or.inr rfl
        · obtain ⟨x, hxa, _⟩ := opaque_anc_gives_chamber h hopy hya
          rw [hca] at hxa; cases hxa
    | some x =>
      cases hcb : chamberAux h agents.length b with
      | none =>
        obtain ⟨hopx, hxa⟩ := chamberAux_is_opaque_anc h hca
        have hx_mem : x ∈ agents := isStrictAncAux_mem hf ha hxa
        have hwx := hwall x hx_mem
        simp only [hopx, ↓reduceIte, hxa, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                   Bool.or_eq_true, decide_eq_true_eq] at hwx
        rcases hwx.1 with rfl | hxb
        · exact Or.inl (Or.inr rfl)
        · obtain ⟨y, hyb, _⟩ := opaque_anc_gives_chamber h hopx hxb
          rw [hcb] at hyb; cases hyb
      | some y =>
        by_cases hxy : x = y
        · subst hxy; exact Or.inl (Or.inl rfl)
        · obtain ⟨hopx, hxa⟩ := chamberAux_is_opaque_anc h hca
          obtain ⟨hopy, hyb⟩ := chamberAux_is_opaque_anc h hcb
          have hx_mem : x ∈ agents := isStrictAncAux_mem hf ha hxa
          have hy_mem : y ∈ agents := isStrictAncAux_mem hf hb hyb
          have hwx := hwall x hx_mem
          have hwy := hwall y hy_mem
          simp only [hopx, ↓reduceIte, hxa, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                     Bool.or_eq_true, decide_eq_true_eq] at hwx
          simp only [hopy, ↓reduceIte, hyb, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                     Bool.or_eq_true, decide_eq_true_eq] at hwy
          rcases hwx.1 with hbx | hxb
          · subst hbx; exact Or.inl (Or.inr rfl)
          · rcases hwy.2 with hay | hya
            · subst hay; exact Or.inr rfl
            · obtain ⟨y', hy'b, hor_xy⟩ := opaque_anc_gives_chamber h hopx hxb
              rw [hcb] at hy'b; cases hy'b
              obtain ⟨x', hx'a, hor_yx⟩ := opaque_anc_gives_chamber h hopy hya
              rw [hca] at hx'a; cases hx'a
              rcases hor_xy with h1 | hx_y
              · exact absurd h1.symm hxy
              · rcases hor_yx with h2 | hy_x
                · exact absurd h2 hxy
                · have hcyc := isStrictAncAux_trans h hx_y hy_x
                  exact absurd hcyc (by rw [hf.acyclic]; decide)
  · intro hch
    simp only [sameChamberOrBorder, Bool.or_eq_true, beq_iff_eq] at hch
    simp only [noOpaqueWall, List.all_eq_true]
    intro s _
    cases hops : h.isOpaque s with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · cases hsa : isStrictAncAux h agents.length s a with
        | false => exact Or.inl rfl
        | true =>
          right
          obtain ⟨ca, hca, hor_s⟩ := opaque_anc_gives_chamber h hops hsa
          have hs_le_b : ∀ {z}, (ca = s ∨ isStrictAncAux h agents.length s ca = true) →
              isStrictAncAux h agents.length ca z = true → z ∈ agents →
              isStrictAncAux h agents.length s z = true := by
            intro z hor hcz hz
            rcases hor with rfl | hs_ca
            · exact hcz
            · exact hf.bounded _ s z hz (isStrictAncAux_trans h hs_ca hcz)
          rcases hch with (heq | hca_b) | hcb_a
          · rw [hca] at heq
            obtain ⟨_, hcab⟩ := chamberAux_is_opaque_anc h heq.symm
            exact Or.inr (hs_le_b hor_s hcab hb)
          · rw [hca] at hca_b; cases hca_b
            rcases hor_s with rfl | hs_b
            · exact Or.inl rfl
            · exact Or.inr hs_b
          · obtain ⟨_, hab⟩ := chamberAux_is_opaque_anc h hcb_a
            exact Or.inr (hf.bounded _ s b hb (isStrictAncAux_trans h hsa hab))
      · cases hsb : isStrictAncAux h agents.length s b with
        | false => exact Or.inl rfl
        | true =>
          right
          obtain ⟨cb, hcb, hor_s⟩ := opaque_anc_gives_chamber h hops hsb
          have hs_le_a : ∀ {z}, (cb = s ∨ isStrictAncAux h agents.length s cb = true) →
              isStrictAncAux h agents.length cb z = true → z ∈ agents →
              isStrictAncAux h agents.length s z = true := by
            intro z hor hcz hz
            rcases hor with rfl | hs_cb
            · exact hcz
            · exact hf.bounded _ s z hz (isStrictAncAux_trans h hs_cb hcz)
          rcases hch with (heq | hca_b) | hcb_a
          · rw [hcb] at heq
            obtain ⟨_, hcba⟩ := chamberAux_is_opaque_anc h heq
            exact Or.inr (hs_le_a hor_s hcba ha)
          · obtain ⟨_, hba⟩ := chamberAux_is_opaque_anc h hca_b
            exact Or.inr (hf.bounded _ s a ha (isStrictAncAux_trans h hsb hba))
          · rw [hcb] at hcb_a; cases hcb_a
            rcases hor_s with rfl | hs_a
            · exact Or.inl rfl
            · exact Or.inr hs_a

-- ----------------------------------------------------------------------------
-- T7a–T7d: Opaque Encapsulation & Topological Event-Horizon Vertex-Cut Theorem
-- ----------------------------------------------------------------------------

/-- `noOpaqueWall` is reflexive (`a` never crosses an opaque wall to reach itself). -/
theorem noOpaqueWall_refl {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (a : A) :
    noOpaqueWall h agents a a = true := by
  simp only [noOpaqueWall, List.all_eq_true]
  intro s _
  cases h.isOpaque s with
  | false => rfl
  | true =>
    cases isStrictAncAux h agents.length s a <;> simp

/-- `noOpaqueWall` is symmetric in the two endpoints. -/
theorem noOpaqueWall_symm {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (a b : A) :
    noOpaqueWall h agents a b = noOpaqueWall h agents b a := by
  simp only [noOpaqueWall]
  congr 1
  funext s
  cases h.isOpaque s with
  | false => rfl
  | true => simp [Bool.and_comm]

private theorem noOpaqueWall_false_of_crossing {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (s a b : A)
    (hs_mem : s ∈ agents) (hs_op : h.isOpaque s = true)
    (hin  : isStrictAncAux h agents.length s a = true)
    (hout : b ≠ s ∧ isStrictAncAux h agents.length s b = false) :
    noOpaqueWall h agents a b = false := by
  simp only [noOpaqueWall, List.all_eq_false]
  refine ⟨s, hs_mem, ?_⟩
  simp [hs_op, hin, hout.1, hout.2]

private theorem noOpaqueWall_imp_in_of_strict {A : Type} [DecidableEq A]
    (h : Hierarchy A) (agents : List A) (s a b : A)
    (hs_mem : s ∈ agents) (hs_op : h.isOpaque s = true)
    (hin : isStrictAncAux h agents.length s a = true)
    (hwall : noOpaqueWall h agents a b = true) :
    b = s ∨ isStrictAncAux h agents.length s b = true := by
  simp only [noOpaqueWall, List.all_eq_true] at hwall
  have hs := hwall s hs_mem
  simp only [hs_op, ↓reduceIte, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  have h1 := hs.1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  exact h1

/-- T7a (outward): An offer (fixed, conditional, or derived) inside an opaque superagent cannot bind externally. -/
theorem opaque_non_piercing {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (s : A)
    (hs_mem : s ∈ sys.agents) (hs_op : sys.hierarchy.isOpaque s = true)
    (po pu : Promise A P O U M)
    (hin  : isStrictAncAux sys.hierarchy sys.agents.length s po.promiser = true)
    (hout : pu.promiser ≠ s ∧ isStrictAncAux sys.hierarchy sys.agents.length s pu.promiser = false) :
    mayBind sys po pu = false := by
  have hwall := noOpaqueWall_false_of_crossing sys.hierarchy sys.agents s
    po.promiser pu.promiser hs_mem hs_op hin hout
  simp [mayBind, structBindable, hwall]

/-- T7a (inward): An external offer cannot pierce into a strict sub-agent's Use. -/
theorem opaque_non_piercing_inward {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (s : A)
    (hs_mem : s ∈ sys.agents) (hs_op : sys.hierarchy.isOpaque s = true)
    (po pu : Promise A P O U M)
    (hout : po.promiser ≠ s ∧ isStrictAncAux sys.hierarchy sys.agents.length s po.promiser = false)
    (hin  : isStrictAncAux sys.hierarchy sys.agents.length s pu.promiser = true) :
    mayBind sys po pu = false := by
  have hwall : noOpaqueWall sys.hierarchy sys.agents po.promiser pu.promiser = false := by
    rw [noOpaqueWall_symm]
    exact noOpaqueWall_false_of_crossing sys.hierarchy sys.agents s
      pu.promiser po.promiser hs_mem hs_op hin hout
  simp [mayBind, structBindable, hwall]

/-- T7b: Interior perturbations of an opaque superagent cannot affect external promises'
    resolved bodies when their reverse causal cone stays outside the superagent's interior. -/
theorem opaque_interior_perturbation_contained {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (α₁ α₂ : Assessment A P)
    (rank : P → Nat) (steps maxS : Nat) (s : A) (ext : P)
    (hclosed : ∀ d, CausalReach (projectSst sys) (.promise d) (.promise ext) →
      ∀ pr, sys.find? d = some pr →
        isStrictAncAux sys.hierarchy sys.agents.length s pr.promiser = false)
    (hagree_ext : ∀ d, (∀ pr, sys.find? d = some pr →
        isStrictAncAux sys.hierarchy sys.agents.length s pr.promiser = false) →
      ∀ obs, α₁ obs d = α₂ obs d) :
    evalStratified sys α₁ rank steps maxS ext =
    evalStratified sys α₂ rank steps maxS ext := by
  apply perturbation_in_reverse_cone
  intro d hd obs
  exact hagree_ext d (hclosed d hd) obs

private theorem mayBind_noOpaqueWall {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (po pu : Promise A P O U M)
    (hmb : mayBind sys po pu = true) :
    noOpaqueWall sys.hierarchy sys.agents po.promiser pu.promiser = true := by
  cases hsb : structBindable sys po pu with
  | false => simp [mayBind, hsb] at hmb
  | true =>
    simp only [structBindable, Bool.and_eq_true] at hsb
    exact hsb.2

private theorem obsEntryDeps_noOpaqueWall {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys) (me : A)
    (strict : Bool) (o : Obs P) (d : P) (b : Bool) (pd : Promise A P O U M)
    (hmem : (d, b) ∈ obsEntryDeps sys me strict o) (hfd : sys.find? d = some pd) :
    noOpaqueWall sys.hierarchy sys.agents pd.promiser me = true := by
  cases o with
  | promise q =>
    simp only [obsEntryDeps] at hmem
    cases hfq : sys.find? q with
    | none => simp [hfq] at hmem
    | some pq =>
      simp only [hfq] at hmem
      split at hmem
      · next hbd =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, _⟩ := hmem
        rw [hfq] at hfd; cases hfd
        simp only [inBoundary, visibleInterior, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbd
        rcases hbd with rfl | ⟨_, hnw⟩
        · exact noOpaqueWall_refl sys.hierarchy sys.agents pd.promiser
        · rw [noOpaqueWall_symm]; exact hnw
      · simp at hmem
  | bindings q =>
    simp only [obsEntryDeps] at hmem
    cases hfq : sys.find? q with
    | none => simp [hfq] at hmem
    | some pq =>
      simp only [hfq] at hmem
      split at hmem
      · next hown =>
        have hme : pq.promiser = me := eq_of_beq hown
        simp only [List.mem_cons, List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨px, ⟨hpx_mem, hmp⟩, rfl, _⟩
        · rw [hfq] at hfd; cases hfd
          rw [hme]; exact noOpaqueWall_refl sys.hierarchy sys.agents me
        · have hpx_eq : px = pd := huniq px hpx_mem pd (List.mem_of_find?_eq_some hfd) (find?_id_eq hfd).symm
          subst hpx_eq
          simp only [mayPartner, hme, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hmp
          cases hio : pq.isOffer with
          | true =>
            simp only [hio, ↓reduceIte, Bool.and_eq_true] at hmp
            rw [← hme, noOpaqueWall_symm]
            exact mayBind_noOpaqueWall sys pq px hmp.1
          | false =>
            simp only [hio, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hmp
            rw [← hme]
            exact mayBind_noOpaqueWall sys px pq hmp.1
      · simp at hmem

private theorem obsDeps_noOpaqueWall {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys) (me : A)
    (strict : Bool) (os : List (Obs P)) (d : P) (b : Bool) (pd : Promise A P O U M)
    (hmem : (d, b) ∈ obsDeps sys me strict os) (hfd : sys.find? d = some pd) :
    noOpaqueWall sys.hierarchy sys.agents pd.promiser me = true := by
  simp only [obsDeps, List.mem_flatMap] at hmem
  obtain ⟨o, _, ho⟩ := hmem
  exact obsEntryDeps_noOpaqueWall sys huniq me strict o d b pd ho hfd

mutual
private theorem condDeps_noOpaqueWall {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys) (me : A) :
    ∀ (neg : Bool) (c : Cond P) (d : P) (strict : Bool) (pd : Promise A P O U M),
      (d, strict) ∈ condDeps sys me neg c →
      sys.find? d = some pd →
      noOpaqueWall sys.hierarchy sys.agents pd.promiser me = true
  | neg, .count k os, d, strict, pd, hmem, hfd => by
    simp only [condDeps] at hmem
    split at hmem
    · simp at hmem
    · exact obsDeps_noOpaqueWall sys huniq me neg os d strict pd hmem hfd
  | neg, .atLeast k cs, d, strict, pd, hmem, hfd => by
    simp only [condDeps] at hmem
    split at hmem
    · simp at hmem
    · exact listCondDeps_noOpaqueWall sys huniq me neg cs d strict pd hmem hfd
  | neg, .not c, d, strict, pd, hmem, hfd =>
    condDeps_noOpaqueWall sys huniq me (!neg) c d strict pd hmem hfd

private theorem listCondDeps_noOpaqueWall {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys) (me : A) :
    ∀ (neg : Bool) (cs : List (Cond P)) (d : P) (strict : Bool) (pd : Promise A P O U M),
      (d, strict) ∈ listCondDeps sys me neg cs →
      sys.find? d = some pd →
      noOpaqueWall sys.hierarchy sys.agents pd.promiser me = true
  | _, [], _, _, _, hmem, _ => by simp [listCondDeps] at hmem
  | neg, c :: rs, d, strict, pd, hmem, hfd => by
    simp only [listCondDeps, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact condDeps_noOpaqueWall sys huniq me neg c d strict pd h1 hfd
    · exact listCondDeps_noOpaqueWall sys huniq me neg rs d strict pd h2 hfd
end

/-- T7c (STRONG LAW II — NO DIRECT CAUSAL CROSSING):
    Every `+LeadsTo` edge in `Φ(S)` respects `noOpaqueWall` between source and target promisers! -/
theorem opaque_no_direct_causal_crossing {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys)
    (d p : P) (pd pp : Promise A P O U M)
    (hfd : sys.find? d = some pd) (hfp : sys.find? p = some pp)
    (hedge : (projectSst sys).hasEdge (.promise d) .leadsTo (.promise p)) :
    noOpaqueWall sys.hierarchy sys.agents pd.promiser pp.promiser = true := by
  obtain ⟨pr, dep, strict, hmem, hd_eq, hp_eq, hdep⟩ := leadsTo_gives_dep sys hedge
  cases hd_eq; cases hp_eq
  have hpr_eq : pr = pp := huniq pr hmem pp (List.mem_of_find?_eq_some hfp) (find?_id_eq hfp).symm
  subst hpr_eq
  cases hbody : pr.body with
  | offer sp =>
    simp only [promiseDeps, hbody] at hdep
    cases sp with
    | fixed _ => simp at hdep
    | conditional _ c => exact condDeps_noOpaqueWall sys huniq pr.promiser false c d strict pd hdep hfd
    | derived obs _ => exact obsDeps_noOpaqueWall sys huniq pr.promiser true obs d strict pd hdep hfd
  | use sp =>
    simp only [promiseDeps, hbody] at hdep
    cases sp with
    | fixed _ => simp at hdep
    | conditional _ c => exact condDeps_noOpaqueWall sys huniq pr.promiser false c d strict pd hdep hfd
    | derived obs _ => exact obsDeps_noOpaqueWall sys huniq pr.promiser true obs d strict pd hdep hfd

/-- T7d (TOPOLOGICAL EVENT-HORIZON VERTEX-CUT THEOREM):
    For any opaque superagent `s`, EVERY causal path in `Φ(S)` from any strict interior promise
    `p_in` (`s ≺⁺ p_in.promiser`) to any exterior promise `p_out` (`¬(s ⪯ p_out.promiser)`)—even
    an enclosing ancestor superagent!—MUST pass through an intermediate surface promise owned by `s`. -/
theorem opaque_event_horizon_cut {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (huniq : UniqueIds sys)
    (s : A) (hs_mem : s ∈ sys.agents) (hs_op : sys.hierarchy.isOpaque s = true) :
    ∀ {x y : SstNode A P}, CausalReach (projectSst sys) x y →
      ∀ (p_in p_out : P) (pin pout : Promise A P O U M),
        x = .promise p_in → y = .promise p_out →
        sys.find? p_in = some pin → sys.find? p_out = some pout →
        isStrictAncAux sys.hierarchy sys.agents.length s pin.promiser = true →
        pout.promiser ≠ s →
        isStrictAncAux sys.hierarchy sys.agents.length s pout.promiser = false →
        ∃ ps ∈ sys.promises, ps.promiser = s ∧
          CausalReach (projectSst sys) (.promise p_in) (.promise ps.id) ∧
          CausalReach (projectSst sys) (.promise ps.id) (.promise p_out) := by
  intro x y hreach
  induction hreach with
  | refl _ =>
    intro p_in p_out pin pout hx hy hfin hfout hin _ hout_anc
    rw [hx] at hy; cases hy
    rw [hfin] at hfout; cases hfout
    rw [hin] at hout_anc; cases hout_anc
  | @step a b c hedge hrest ih =>
    intro p_in p_out pin pout ha hc hfin hfout hin hout_ne hout_anc
    obtain ⟨pr_mid, dep, _, hmid_mem, ha', hb', _⟩ := leadsTo_gives_dep sys hedge
    rw [ha] at ha'; cases ha'
    have hmid_find : sys.find? pr_mid.id = some pr_mid :=
      find?_eq_some_of_unique sys huniq pr_mid hmid_mem
    have hedge' : (projectSst sys).hasEdge (.promise p_in) .leadsTo (.promise pr_mid.id) := by
      rw [← ha, ← hb']; exact hedge
    have hwall := opaque_no_direct_causal_crossing sys huniq p_in pr_mid.id pin pr_mid hfin hmid_find hedge'
    rcases noOpaqueWall_imp_in_of_strict sys.hierarchy sys.agents s pin.promiser pr_mid.promiser
        hs_mem hs_op hin hwall with hsurf | hstill_in
    · refine ⟨pr_mid, hmid_mem, hsurf, .step hedge' (.refl _), ?_⟩
      rw [← hb', ← hc]; exact hrest
    · obtain ⟨ps, hps_mem, hps_surf, h1, h2⟩ :=
        ih pr_mid.id p_out pr_mid pout hb' hc hmid_find hfout hstill_in hout_ne hout_anc
      exact ⟨ps, hps_mem, hps_surf, .step hedge' h1, h2⟩

end Baugr
