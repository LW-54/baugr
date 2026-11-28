/-
  Baugr.Thm.Superagent — O(1) Opaque-Chamber Equivalence Theorem (T0),
  Non-Piercing Encapsulation, Interior Isolation, and the Topological
  Event-Horizon Vertex-Cut Theorem (Law II / T7)
-/
import Baugr.Thm.LightCone

namespace Baugr

-- ----------------------------------------------------------------------------
-- T0: O(1) Opaque-Chamber Equivalence (`noOpaqueWall <-> sameChamberOrBorder`)
-- ----------------------------------------------------------------------------

private theorem isStrictAncAux_mono {A : Type} [DecidableEq A] (c : Containment A) :
    ∀ {m n : Nat} {s a : A}, m ≤ n → isStrictAncAux c m s a = true → isStrictAncAux c n s a = true
  | 0, _, _, _, _, h0 => by simp [isStrictAncAux] at h0
  | m + 1, 0, _, _, hle, _ => by omega
  | m + 1, n + 1, s, a, hle, hm => by
      simp only [isStrictAncAux] at hm ⊢
      cases hp : c.parent a with
      | none => simp [hp] at hm
      | some p =>
        simp only [hp] at hm ⊢
        split at hm
        · next heq => simp [heq]
        · next hne =>
          simp only [hne, ↓reduceIte]
          exact isStrictAncAux_mono c (by omega) hm

private theorem isStrictAncAux_trans {A : Type} [DecidableEq A] (c : Containment A) :
    ∀ {m n : Nat} {x y z : A},
      isStrictAncAux c m x y = true → isStrictAncAux c n y z = true →
      isStrictAncAux c (m + n) x z = true
  | _, 0, _, _, _, _, hyz => by simp [isStrictAncAux] at hyz
  | m, n + 1, x, y, z, hxy, hyz => by
      simp only [isStrictAncAux] at hyz
      cases hp : c.parent z with
      | none => simp [hp] at hyz
      | some p =>
        simp only [hp] at hyz
        have hstep : isStrictAncAux c (m + (n + 1)) x z =
            if p = x then true else isStrictAncAux c (m + n) x p := by
          have : m + (n + 1) = (m + n) + 1 := by omega
          rw [this]; simp [isStrictAncAux, hp]
        rw [hstep]
        split
        · rfl
        · split at hyz
          · next hpy =>
            subst hpy
            exact isStrictAncAux_mono c (by omega) hxy
          · exact isStrictAncAux_trans c hxy hyz

private theorem chamberAux_is_opaque_anc {A : Type} [DecidableEq A] (c : Containment A) :
    ∀ {n : Nat} {a ch : A}, chamberAux c n a = some ch →
      c.isOpaque ch = true ∧ isStrictAncAux c n ch a = true
  | 0, _, _, hc => by simp [chamberAux] at hc
  | n + 1, a, ch, hc => by
      simp only [chamberAux] at hc
      cases hp : c.parent a with
      | none => simp [hp] at hc
      | some p =>
        simp only [hp] at hc
        cases hop : c.isOpaque p with
        | true =>
          simp only [hop, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨hop, by simp [isStrictAncAux, hp]⟩
        | false =>
          simp only [hop, Bool.false_eq_true, ↓reduceIte] at hc
          obtain ⟨hopc, hanc⟩ := chamberAux_is_opaque_anc c hc
          refine ⟨hopc, ?_⟩
          simp only [isStrictAncAux, hp]
          split
          · rfl
          · exact hanc

private theorem opaque_anc_gives_chamber {A : Type} [DecidableEq A] (c : Containment A) :
    ∀ {n : Nat} {s a : A},
      c.isOpaque s = true → isStrictAncAux c n s a = true →
      ∃ ch, chamberAux c n a = some ch ∧ (ch = s ∨ isStrictAncAux c n s ch = true)
  | 0, _, _, _, hanc => by simp [isStrictAncAux] at hanc
  | n + 1, s, a, hops, hanc => by
      simp only [isStrictAncAux] at hanc
      cases hp : c.parent a with
      | none => simp [hp] at hanc
      | some p =>
        simp only [hp] at hanc
        by_cases hps : p = s
        · subst hps
          exact ⟨p, by simp [chamberAux, hp, hops], Or.inl rfl⟩
        · simp only [hps, ↓reduceIte] at hanc
          cases hopp : c.isOpaque p with
          | true =>
            exact ⟨p, by simp [chamberAux, hp, hopp], Or.inr (isStrictAncAux_mono c (by omega) hanc)⟩
          | false =>
            obtain ⟨ch, hch, hor⟩ := opaque_anc_gives_chamber c hops hanc
            refine ⟨ch, by simp [chamberAux, hp, hopp, hch], ?_⟩
            rcases hor with rfl | hs_ch
            · exact Or.inl rfl
            · exact Or.inr (isStrictAncAux_mono c (by omega) hs_ch)

private theorem isStrictAncAux_mem {A : Type} [DecidableEq A] {c : Containment A} {agents : List A}
    (hf : ValidForest c agents) :
    ∀ {n : Nat} {s a : A}, a ∈ agents → isStrictAncAux c n s a = true → s ∈ agents
  | 0, _, _, _, hanc => by simp [isStrictAncAux] at hanc
  | n + 1, s, a, ha, hanc => by
      simp only [isStrictAncAux] at hanc
      cases hp : c.parent a with
      | none => simp [hp] at hanc
      | some p =>
        have hp_mem : p ∈ agents := hf.parent_mem a ha p hp
        simp only [hp] at hanc
        by_cases hps : p = s
        · rwa [← hps]
        · simp only [hps, ↓reduceIte] at hanc
          exact isStrictAncAux_mem hf hp_mem hanc

/-- T0 (OPAQUE-CHAMBER THEOREM): On any valid finite containment forest, `noOpaqueWall` is
    EXACTLY equivalent to the 3-comparison O(1) chamber check `sameChamberOrBorder`! -/
theorem noOpaqueWall_iff_sameChamberOrBorder {A : Type} [DecidableEq A]
    (c : Containment A) (agents : List A) (hf : ValidForest c agents)
    (a b : A) (ha : a ∈ agents) (hb : b ∈ agents) :
    noOpaqueWall c agents a b = sameChamberOrBorder c agents.length a b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hwall
    simp only [noOpaqueWall, List.all_eq_true] at hwall
    simp only [sameChamberOrBorder, Bool.or_eq_true, beq_iff_eq]
    cases hca : chamberAux c agents.length a with
    | none =>
      cases hcb : chamberAux c agents.length b with
      | none => exact Or.inl (Or.inl rfl)
      | some y =>
        obtain ⟨hopy, hyb⟩ := chamberAux_is_opaque_anc c hcb
        have hy_mem : y ∈ agents := isStrictAncAux_mem hf hb hyb
        have hwy := hwall y hy_mem
        simp only [hopy, ↓reduceIte, hyb, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                   Bool.or_eq_true, decide_eq_true_eq] at hwy
        rcases hwy.2 with rfl | hya
        · exact Or.inr rfl
        · obtain ⟨x, hxa, _⟩ := opaque_anc_gives_chamber c hopy hya
          rw [hca] at hxa; cases hxa
    | some x =>
      cases hcb : chamberAux c agents.length b with
      | none =>
        obtain ⟨hopx, hxa⟩ := chamberAux_is_opaque_anc c hca
        have hx_mem : x ∈ agents := isStrictAncAux_mem hf ha hxa
        have hwx := hwall x hx_mem
        simp only [hopx, ↓reduceIte, hxa, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                   Bool.or_eq_true, decide_eq_true_eq] at hwx
        rcases hwx.1 with rfl | hxb
        · exact Or.inl (Or.inr rfl)
        · obtain ⟨y, hyb, _⟩ := opaque_anc_gives_chamber c hopx hxb
          rw [hcb] at hyb; cases hyb
      | some y =>
        by_cases hxy : x = y
        · subst hxy; exact Or.inl (Or.inl rfl)
        · obtain ⟨hopx, hxa⟩ := chamberAux_is_opaque_anc c hca
          obtain ⟨hopy, hyb⟩ := chamberAux_is_opaque_anc c hcb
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
            · obtain ⟨y', hy'b, hor_xy⟩ := opaque_anc_gives_chamber c hopx hxb
              rw [hcb] at hy'b; cases hy'b
              obtain ⟨x', hx'a, hor_yx⟩ := opaque_anc_gives_chamber c hopy hya
              rw [hca] at hx'a; cases hx'a
              rcases hor_xy with h1 | hx_y
              · exact absurd h1.symm hxy
              · rcases hor_yx with h2 | hy_x
                · exact absurd h2 hxy
                · have hcyc := isStrictAncAux_trans c hx_y hy_x
                  exact absurd hcyc (by rw [hf.acyclic]; decide)
  · intro hch
    simp only [sameChamberOrBorder, Bool.or_eq_true, beq_iff_eq] at hch
    simp only [noOpaqueWall, List.all_eq_true]
    intro s _
    cases hops : c.isOpaque s with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · cases hsa : isStrictAncAux c agents.length s a with
        | false => exact Or.inl rfl
        | true =>
          right
          obtain ⟨ca, hca, hor_s⟩ := opaque_anc_gives_chamber c hops hsa
          have hs_le_b : ∀ {z}, (ca = s ∨ isStrictAncAux c agents.length s ca = true) →
              isStrictAncAux c agents.length ca z = true → z ∈ agents →
              isStrictAncAux c agents.length s z = true := by
            intro z hor hcz hz
            rcases hor with rfl | hs_ca
            · exact hcz
            · exact hf.bounded _ s z hz (isStrictAncAux_trans c hs_ca hcz)
          rcases hch with (heq | hca_b) | hcb_a
          · rw [hca] at heq
            obtain ⟨_, hcab⟩ := chamberAux_is_opaque_anc c heq.symm
            exact Or.inr (hs_le_b hor_s hcab hb)
          · rw [hca] at hca_b; cases hca_b
            rcases hor_s with rfl | hs_b
            · exact Or.inl rfl
            · exact Or.inr hs_b
          · obtain ⟨_, hab⟩ := chamberAux_is_opaque_anc c hcb_a
            exact Or.inr (hf.bounded _ s b hb (isStrictAncAux_trans c hsa hab))
      · cases hsb : isStrictAncAux c agents.length s b with
        | false => exact Or.inl rfl
        | true =>
          right
          obtain ⟨cb, hcb, hor_s⟩ := opaque_anc_gives_chamber c hops hsb
          have hs_le_a : ∀ {z}, (cb = s ∨ isStrictAncAux c agents.length s cb = true) →
              isStrictAncAux c agents.length cb z = true → z ∈ agents →
              isStrictAncAux c agents.length s z = true := by
            intro z hor hcz hz
            rcases hor with rfl | hs_cb
            · exact hcz
            · exact hf.bounded _ s z hz (isStrictAncAux_trans c hs_cb hcz)
          rcases hch with (heq | hca_b) | hcb_a
          · rw [hcb] at heq
            obtain ⟨_, hcba⟩ := chamberAux_is_opaque_anc c heq
            exact Or.inr (hs_le_a hor_s hcba ha)
          · obtain ⟨_, hba⟩ := chamberAux_is_opaque_anc c hca_b
            exact Or.inr (hf.bounded _ s a ha (isStrictAncAux_trans c hsb hba))
          · rw [hcb] at hcb_a; cases hcb_a
            rcases hor_s with rfl | hs_a
            · exact Or.inl rfl
            · exact Or.inr hs_a

-- ----------------------------------------------------------------------------
-- Law II: Opaque Non-Piercing & Topological Event-Horizon Vertex-Cut Theorem
-- ----------------------------------------------------------------------------

theorem noOpaqueWall_refl {A : Type} [DecidableEq A]
    (c : Containment A) (agents : List A) (a : A) :
    noOpaqueWall c agents a a = true := by
  simp only [noOpaqueWall, List.all_eq_true]
  intro s _
  cases c.isOpaque s with
  | false => rfl
  | true =>
    cases isStrictAncAux c agents.length s a <;> simp

theorem noOpaqueWall_symm {A : Type} [DecidableEq A]
    (c : Containment A) (agents : List A) (a b : A) :
    noOpaqueWall c agents a b = noOpaqueWall c agents b a := by
  simp only [noOpaqueWall]
  congr 1
  funext s
  cases c.isOpaque s with
  | false => rfl
  | true => simp [Bool.and_comm]

private theorem noOpaqueWall_false_of_crossing {A : Type} [DecidableEq A]
    (c : Containment A) (agents : List A) (s a b : A)
    (hs_mem : s ∈ agents) (hs_op : c.isOpaque s = true)
    (hin  : isStrictAncAux c agents.length s a = true)
    (hout : b ≠ s ∧ isStrictAncAux c agents.length s b = false) :
    noOpaqueWall c agents a b = false := by
  simp only [noOpaqueWall, List.all_eq_false]
  refine ⟨s, hs_mem, ?_⟩
  simp [hs_op, hin, hout.1, hout.2]

private theorem noOpaqueWall_imp_in_of_strict {A : Type} [DecidableEq A]
    (c : Containment A) (agents : List A) (s a b : A)
    (hs_mem : s ∈ agents) (hs_op : c.isOpaque s = true)
    (hin : isStrictAncAux c agents.length s a = true)
    (hwall : noOpaqueWall c agents a b = true) :
    b = s ∨ isStrictAncAux c agents.length s b = true := by
  simp only [noOpaqueWall, List.all_eq_true] at hwall
  have hs := hwall s hs_mem
  simp only [hs_op, ↓reduceIte, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  have h1 := hs.1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  exact h1

/-- T7a (outward): An exterior agent can NEVER observe a promise made strictly inside an opaque
    superagent — even if that promise's visibility scope includes every agent! -/
theorem opaque_non_piercing {A P B V : Type} [DecidableEq A]
    (g : PromiseGraph A P B V) (s : A)
    (hs_mem : s ∈ g.agents) (hs_op : g.containment.isOpaque s = true)
    (ext : A) (p_in : P)
    (hin  : isStrictAncAux g.containment g.agents.length s (g.promiser p_in) = true)
    (hout : ext ≠ s ∧ isStrictAncAux g.containment g.agents.length s ext = false) :
    canObserve g ext p_in = false := by
  have hwall : noOpaqueWall g.containment g.agents ext (g.promiser p_in) = false := by
    rw [noOpaqueWall_symm]
    exact noOpaqueWall_false_of_crossing g.containment g.agents s (g.promiser p_in) ext hs_mem hs_op hin hout
  simp [canObserve, hwall]

/-- T7a (inward): A strict interior sub-agent can NEVER observe an exterior promise across an opaque wall. -/
theorem opaque_non_piercing_inward {A P B V : Type} [DecidableEq A]
    (g : PromiseGraph A P B V) (s : A)
    (hs_mem : s ∈ g.agents) (hs_op : g.containment.isOpaque s = true)
    (a_in : A) (p_ext : P)
    (hin  : isStrictAncAux g.containment g.agents.length s a_in = true)
    (hout : g.promiser p_ext ≠ s ∧ isStrictAncAux g.containment g.agents.length s (g.promiser p_ext) = false) :
    canObserve g a_in p_ext = false := by
  have hwall := noOpaqueWall_false_of_crossing g.containment g.agents s a_in (g.promiser p_ext) hs_mem hs_op hin hout
  simp [canObserve, hwall]

/-- T7b: Interior perturbations of an opaque superagent cannot affect external promises
    whose reverse causal light cone stays outside the superagent's interior (for ANY `V`!). -/
theorem opaque_interior_perturbation_contained {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (α₁ α₂ : Assessment A P V)
    (rank : P → Nat) (maxS : Nat) (s : A) (ext : P)
    (hclosed : ∀ d, CausalReach (projectSst g) (.promise d) (.promise ext) →
      isStrictAncAux g.containment g.agents.length s (g.promiser d) = false)
    (hagree_ext : ∀ d, isStrictAncAux g.containment g.agents.length s (g.promiser d) = false →
      ∀ obs, α₁ obs d = α₂ obs d) :
    evalGraph g α₁ rank maxS ext = evalGraph g α₂ rank maxS ext := by
  apply perturbation_in_reverse_cone
  intro d hd obs
  exact hagree_ext d (hclosed d hd) obs

/-- T7c (STRONG LAW II — NO DIRECT CAUSAL CROSSING):
    Every `+LeadsTo` edge in `Φ(g)` respects `noOpaqueWall` between source and target promisers! -/
theorem opaque_no_direct_causal_crossing {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V) (d p : P)
    (hedge : (projectSst g).hasEdge (.promise d) .leadsTo (.promise p)) :
    noOpaqueWall g.containment g.agents (g.promiser d) (g.promiser p) = true := by
  obtain ⟨pr, _, dep, hdep, hd_eq, hp_eq⟩ := leadsTo_gives_dep g hedge
  cases hd_eq; cases hp_eq
  have hobs : ((d != p) && canObserve g (g.promiser p) d && g.observes p d) = true :=
    (List.mem_filter.mp hdep).2
  simp only [canObserve, Bool.and_eq_true] at hobs
  rw [noOpaqueWall_symm]
  exact hobs.1.2.2

/-- T7d (TOPOLOGICAL EVENT-HORIZON VERTEX-CUT THEOREM):
    For any opaque superagent `s`, EVERY causal path in `Φ(g)` from any strict interior promise
    `p_in` (`s ≺⁺ promiser p_in`) to any exterior promise `p_out` (`¬(s ⪯ promiser p_out)`) —
    even an enclosing parent superagent above `s`! — MUST pass through an intermediate
    surface promise owned by `s`. -/
theorem opaque_event_horizon_cut {A P B V : Type} [DecidableEq A] [DecidableEq P]
    (g : PromiseGraph A P B V)
    (s : A) (hs_mem : s ∈ g.agents) (hs_op : g.containment.isOpaque s = true) :
    ∀ {x y : SstNode A P}, CausalReach (projectSst g) x y →
      ∀ (p_in p_out : P),
        x = .promise p_in → y = .promise p_out →
        isStrictAncAux g.containment g.agents.length s (g.promiser p_in) = true →
        g.promiser p_out ≠ s →
        isStrictAncAux g.containment g.agents.length s (g.promiser p_out) = false →
        ∃ ps ∈ g.promises, g.promiser ps = s ∧
          CausalReach (projectSst g) (.promise p_in) (.promise ps) ∧
          CausalReach (projectSst g) (.promise ps) (.promise p_out) := by
  intro x y hreach
  induction hreach with
  | refl _ =>
    intro p_in p_out hx hy hin _ hout_anc
    rw [hx] at hy; cases hy
    rw [hin] at hout_anc; cases hout_anc
  | @step a b c hedge hrest ih =>
    intro p_in p_out ha hc hin hout_ne hout_anc
    obtain ⟨pr_mid, hmid_mem, _, _, ha', hb'⟩ := leadsTo_gives_dep g hedge
    rw [ha] at ha'; cases ha'
    have hedge' : (projectSst g).hasEdge (.promise p_in) .leadsTo (.promise pr_mid) := by
      rw [← ha, ← hb']; exact hedge
    have hwall := opaque_no_direct_causal_crossing g p_in pr_mid hedge'
    rcases noOpaqueWall_imp_in_of_strict g.containment g.agents s (g.promiser p_in) (g.promiser pr_mid)
        hs_mem hs_op hin hwall with hsurf | hstill_in
    · refine ⟨pr_mid, hmid_mem, hsurf, .step hedge' (.refl _), ?_⟩
      rw [← hb', ← hc]; exact hrest
    · obtain ⟨ps, hps_mem, hps_surf, h1, h2⟩ :=
        ih pr_mid p_out hb' hc hstill_in hout_ne hout_anc
      exact ⟨ps, hps_mem, hps_surf, .step hedge' h1, h2⟩

end Baugr
