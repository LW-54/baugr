/-
  Baugr.Thm.Autonomy — Promise Theory Axiom of Autonomy (T4)
  Adding an unaccepted offer/imposition from an external agent cannot alter any
  existing promise's condition evaluation, local observation view, or derived body —
  unconditionally, with ZERO syntactic side-conditions!
-/
import Baugr.Thm.Quenching

namespace Baugr

private theorem find?_append_of_ne {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M) (q : P) (hne : q ≠ extra.id) :
    ({ sys with promises := sys.promises ++ [extra] } : PromiseSystem A P O U M).find? q =
    sys.find? q := by
  simp only [PromiseSystem.find?, List.find?_append]
  cases sys.promises.find? (fun x => x.id == q) with
  | some _ => simp
  | none =>
    have hb : (extra.id == q) = false := by simp [beq_eq_false_iff_ne, Ne.symm hne]
    simp [hb]

private theorem find?_append_self_of_fresh {A P O U M : Type} [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (hfresh : sys.find? extra.id = none) :
    ({ sys with promises := sys.promises ++ [extra] } : PromiseSystem A P O U M).find? extra.id =
    some extra := by
  simp only [PromiseSystem.find?, List.find?_append]
  have hnone : sys.promises.find? (fun x => x.id == extra.id) = none := hfresh
  simp [hnone]

private theorem partnerOverlap_append_eq {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M) (S : State P O U)
    (me : A) (pq px : Promise A P O U M) :
    partnerOverlap { sys with promises := sys.promises ++ [extra] } S me pq px =
    partnerOverlap sys S me pq px := rfl

private theorem isUse_false_of_isOffer {A P O U M : Type}
    (extra : Promise A P O U M) (hoff : extra.isOffer = true) :
    extra.isUse = false := by
  cases h : extra.body <;> simp_all [Promise.isOffer, Promise.isUse]

private theorem mayBind_to_offer_false {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (po extra : Promise A P O U M)
    (hoff : extra.isOffer = true) :
    mayBind sys po extra = false := by
  have hnotuse := isUse_false_of_isOffer extra hoff
  simp [mayBind, structBindable, hnotuse]

private theorem mayPartner_extra_false {A P O U M : Type} [DecidableEq A]
    (sys : PromiseSystem A P O U M) (extra pq : Promise A P O U M) (me : A)
    (hoff : extra.isOffer = true)
    (hpq_mem : pq ∈ sys.promises)
    (hunacc : ∀ pu ∈ sys.promises, mayBind sys extra pu = false) :
    mayPartner sys me pq extra = false := by
  simp only [mayPartner]
  split
  · rfl
  · split
    · simp [mayBind_to_offer_false sys pq extra hoff]
    · simp [hunacc pq hpq_mem]

theorem evalObsCount_unaccepted_offer_inert {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (α : Assessment A P) (S : State P O U) (me : A)
    (hoff     : extra.isOffer = true)
    (hfresh   : sys.find? extra.id = none)
    (hext     : extra.promiser ≠ me)
    (hnot_int : visibleInterior sys.hierarchy sys.agents me extra.promiser = false)
    (hunacc   : ∀ pu ∈ sys.promises, mayBind sys extra pu = false) (o : Obs P) :
    evalObsCount { sys with promises := sys.promises ++ [extra] } α S me o =
    evalObsCount sys α S me o := by
  have hne_beq : (extra.promiser == me) = false := by simp [beq_eq_false_iff_ne, hext]
  cases o with
  | promise q =>
    by_cases hq : q = extra.id
    · subst hq
      simp only [evalObsCount, find?_append_self_of_fresh sys extra hfresh, hfresh]
      simp [inBoundary, hne_beq, hnot_int]
    · simp [evalObsCount, find?_append_of_ne sys extra q hq]
  | bindings q =>
    by_cases hq : q = extra.id
    · subst hq
      simp only [evalObsCount, find?_append_self_of_fresh sys extra hfresh, hfresh]
      simp [hne_beq]
    · simp only [evalObsCount, find?_append_of_ne sys extra q hq]
      cases hfq : sys.find? q with
      | none => rfl
      | some pq =>
        have hpq_mem : pq ∈ sys.promises := List.mem_of_find?_eq_some hfq
        simp only [partnerOverlap_append_eq, countP_append_singleton]
        have hx : partnerOverlap sys S me pq extra = none := by
          simp [partnerOverlap, mayPartner_extra_false sys extra pq me hoff hpq_mem hunacc]
        simp [hx]

theorem evalObsSum_unaccepted_offer_inert {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (α : Assessment A P) (S : State P O U) (me : A)
    (hoff     : extra.isOffer = true)
    (hfresh   : sys.find? extra.id = none)
    (hext     : extra.promiser ≠ me)
    (hnot_int : visibleInterior sys.hierarchy sys.agents me extra.promiser = false)
    (hunacc   : ∀ pu ∈ sys.promises, mayBind sys extra pu = false) :
    ∀ (os : List (Obs P)),
      evalObsSum { sys with promises := sys.promises ++ [extra] } α S me os =
      evalObsSum sys α S me os
  | [] => rfl
  | o :: rs => by
    simp only [evalObsSum]
    rw [evalObsCount_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc o,
        evalObsSum_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc rs]

mutual
theorem evalCond_unaccepted_offer_inert {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (α : Assessment A P) (S : State P O U) (me : A)
    (hoff     : extra.isOffer = true)
    (hfresh   : sys.find? extra.id = none)
    (hext     : extra.promiser ≠ me)
    (hnot_int : visibleInterior sys.hierarchy sys.agents me extra.promiser = false)
    (hunacc   : ∀ pu ∈ sys.promises, mayBind sys extra pu = false) :
    ∀ (c : Cond P),
      evalCond { sys with promises := sys.promises ++ [extra] } α S me c =
      evalCond sys α S me c
  | .count k os => by
    simp only [evalCond]
    rw [evalObsSum_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc os]
  | .atLeast k cs => by
    simp only [evalCond]
    rw [countSat_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc cs]
  | .not c => by
    simp only [evalCond]
    rw [evalCond_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc c]

theorem countSat_unaccepted_offer_inert {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (α : Assessment A P) (S : State P O U) (me : A)
    (hoff     : extra.isOffer = true)
    (hfresh   : sys.find? extra.id = none)
    (hext     : extra.promiser ≠ me)
    (hnot_int : visibleInterior sys.hierarchy sys.agents me extra.promiser = false)
    (hunacc   : ∀ pu ∈ sys.promises, mayBind sys extra pu = false) :
    ∀ (cs : List (Cond P)),
      countSat { sys with promises := sys.promises ++ [extra] } α S me cs =
      countSat sys α S me cs
  | [] => rfl
  | c :: rs => by
    simp only [countSat]
    rw [evalCond_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc c,
        countSat_unaccepted_offer_inert sys extra α S me hoff hfresh hext hnot_int hunacc rs]
end

theorem buildLocalObs_unaccepted_offer_inert {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (α : Assessment A P) (S : State P O U) (me : A) (obs : List (Obs P))
    (hoff     : extra.isOffer = true)
    (hfresh   : sys.find? extra.id = none)
    (hext     : extra.promiser ≠ me)
    (hnot_int : visibleInterior sys.hierarchy sys.agents me extra.promiser = false)
    (hunacc   : ∀ pu ∈ sys.promises, mayBind sys extra pu = false) :
    buildLocalObs { sys with promises := sys.promises ++ [extra] } α S me obs =
    buildLocalObs sys α S me obs := by
  have hne_beq : (extra.promiser == me) = false := by simp [beq_eq_false_iff_ne, hext]
  simp only [buildLocalObs]
  congr 1
  · apply list_filterMap_congr
    intro o _
    cases o with
    | promise q =>
      by_cases hq : q = extra.id
      · subst hq
        dsimp only
        rw [find?_append_self_of_fresh sys extra hfresh, hfresh]
        cases S extra.id <;> simp [inBoundary, hne_beq, hnot_int]
      · simp [find?_append_of_ne sys extra q hq]
    | bindings _ => rfl
  · apply list_flatMap_congr
    intro o _
    cases o with
    | promise _ => rfl
    | bindings q =>
      by_cases hq : q = extra.id
      · subst hq
        dsimp only
        rw [find?_append_self_of_fresh sys extra hfresh, hfresh]
        cases S extra.id <;> simp [hne_beq]
      · simp only [find?_append_of_ne sys extra q hq]
        cases hfq : sys.find? q with
        | none => simp
        | some pq =>
          have hpq_mem : pq ∈ sys.promises := List.mem_of_find?_eq_some hfq
          cases S q with
          | none => simp
          | some _ =>
            dsimp only
            split
            · simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                         partnerOverlap_append_eq]
              have hx : partnerOverlap sys S me pq extra = none := by
                simp [partnerOverlap, mayPartner_extra_false sys extra pq me hoff hpq_mem hunacc]
              simp [hx]
            · rfl

/-- T4: Axiom of Autonomy — a fresh unaccepted offer/imposition from an external agent
    (not `pr.promiser` and not a directly visible interior sub-agent of `pr.promiser`)
    is 100% unconditionally inert on `quenchStep` (fixed, conditional, and value-derived promises). -/
theorem autonomy_unaccepted_offer_inert {A P O U M : Type} [DecidableEq A] [DecidableEq P]
    (sys : PromiseSystem A P O U M) (extra : Promise A P O U M)
    (α : Assessment A P) (S : State P O U)
    (hoff     : extra.isOffer = true)
    (hfresh   : sys.find? extra.id = none)
    (hunacc   : ∀ pu ∈ sys.promises, mayBind sys extra pu = false)
    (pr : Promise A P O U M)
    (hfind    : sys.find? pr.id = some pr)
    (hext     : extra.promiser ≠ pr.promiser)
    (hnot_int : visibleInterior sys.hierarchy sys.agents pr.promiser extra.promiser = false) :
    quenchStep { sys with promises := sys.promises ++ [extra] } α S pr.id =
    quenchStep sys α S pr.id := by
  have hne : pr.id ≠ extra.id := by
    intro heq; rw [heq] at hfind; rw [hfresh] at hfind; cases hfind
  have hfind' := find?_append_of_ne sys extra pr.id hne
  simp only [quenchStep, hfind', hfind]
  cases hbody : pr.body with
  | offer sp =>
    cases sp with
    | fixed _ => rfl
    | conditional _ c =>
      simp only [evalSpec]
      rw [evalCond_unaccepted_offer_inert sys extra α S pr.promiser hoff hfresh hext hnot_int hunacc c]
    | derived obs _ =>
      simp only [evalSpec]
      rw [buildLocalObs_unaccepted_offer_inert sys extra α S pr.promiser obs hoff hfresh hext hnot_int hunacc]
  | use sp =>
    cases sp with
    | fixed _ => rfl
    | conditional _ c =>
      simp only [evalSpec]
      rw [evalCond_unaccepted_offer_inert sys extra α S pr.promiser hoff hfresh hext hnot_int hunacc c]
    | derived obs _ =>
      simp only [evalSpec]
      rw [buildLocalObs_unaccepted_offer_inert sys extra α S pr.promiser obs hoff hfresh hext hnot_int hunacc]

end Baugr
