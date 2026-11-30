/-
  CoffeeV2.Dispenser — Per-Agent Formal Proof over Real Rust MIR (`dispenser_vend`,
  `dispenser_restock`, `offers_drink`)
  Proves panic-freedom, NO FREE DRINKS, EXACT STOCK CONSERVATION, DYNAMIC WITHDRAWAL
  EQUIVALENCE (`offer = true ↔ stock > 0`), 6-layer `FullAutonomy`, and static Baugr properties.
-/
import Aeneas
import Baugr
import CoffeeAeneasCore
import CoffeeV2.Types

set_option maxHeartbeats 1000000

namespace CoffeeV2.Dispenser

open Baugr CoffeeV2

def stockVal (st : coffee_aeneas_core.DispenserState) : coffee_aeneas_core.CoreDrink → Nat
  | .Espresso => st.esp.val
  | .Latte    => st.lat.val
  | .Cocoa    => st.coc.val

def priceVal : coffee_aeneas_core.CoreDrink → Aeneas.Std.U32
  | .Espresso => 100#u32
  | .Latte    => 150#u32
  | .Cocoa    => 120#u32

def outcomeToDirs (drink : coffee_aeneas_core.CoreDrink)
    (out : coffee_aeneas_core.VendOutcome) : List CoffeeDir :=
  if out.vended then
    [ { source := toBaugrAgent out.source, kind := .impose
        body := .deduct out.charged_cents.val, cond := none
        target := [.coinBox]
        scope := [toBaugrAgent out.source, .coinBox, .display] }
    , { source := toBaugrAgent out.source, kind := .offer
        body := .vended (toBaugrDrink drink), cond := none
        target := [.stdin]
        scope := [toBaugrAgent out.source, .stdin, .display] } ]
  else
    []

private theorem u8_gt_zero_iff (x : Aeneas.Std.U8) :
    (decide (x > 0#u8) = true) ↔ x.val > 0 := by
  simp only [decide_eq_true_eq, gt_iff_lt, Aeneas.Std.UScalar.lt_equiv]
  rfl

private theorem u8_sat_sub_one (x : Aeneas.Std.U8) (hpos : x.val > 0) :
    (Aeneas.Std.core.num.U8.saturating_sub x 1#u8).val + 1 = x.val := by
  have hlt : x.val < 256 := x.hBounds
  change (BitVec.ofNat 8 (Max.max 0 (x.val - 1))).toNat + 1 = x.val
  rw [BitVec.toNat_ofNat]
  omega

/-- Helper: `stock_of` is total and equals `stockVal`. -/
theorem rust_stock_of_total (st : coffee_aeneas_core.DispenserState)
    (d : coffee_aeneas_core.CoreDrink) :
    ∃ q : Aeneas.Std.U8, coffee_aeneas_core.stock_of st d = Aeneas.Std.Result.ok q ∧
      q.val = stockVal st d := by
  cases d
  · exact ⟨st.esp, rfl, rfl⟩
  · exact ⟨st.lat, rfl, rfl⟩
  · exact ⟨st.coc, rfl, rfl⟩

/-- **THEOREM 1 (Dynamic Offer Predicate Equivalence on Real Rust `offers_drink`)**:
    For EVERY `st` and `d`, `offers_drink st d` never panics and returns `true`
    IF AND ONLY IF the drink's stock is strictly positive! -/
theorem rust_offers_drink_iff (st : coffee_aeneas_core.DispenserState)
    (d : coffee_aeneas_core.CoreDrink) :
    ∃ b : Bool, coffee_aeneas_core.offers_drink st d = Aeneas.Std.Result.ok b ∧
      (b = true ↔ stockVal st d > 0) := by
  unfold coffee_aeneas_core.offers_drink
  rcases rust_stock_of_total st d with ⟨q, hq, hval⟩
  rw [hq]
  refine ⟨decide (q > 0#u8), by simp only [Aeneas.Std.bind_ok], ?_⟩
  rw [u8_gt_zero_iff, hval]

/-- **THEOREM 2 (Panic-Free Saturating Restock on Real Rust `dispenser_restock`)**. -/
theorem rust_dispenser_restock_total
    (st : coffee_aeneas_core.DispenserState) (b : coffee_aeneas_core.RestockBatch) :
    ∃ st' : coffee_aeneas_core.DispenserState,
      coffee_aeneas_core.dispenser_restock st b = Aeneas.Std.Result.ok st' ∧
      st'.esp = Aeneas.Std.core.num.U8.saturating_add st.esp b.esp_qty ∧
      st'.lat = Aeneas.Std.core.num.U8.saturating_add st.lat b.lat_qty ∧
      st'.coc = Aeneas.Std.core.num.U8.saturating_add st.coc b.coc_qty := by
  unfold coffee_aeneas_core.dispenser_restock
  let e := Aeneas.Std.core.num.U8.saturating_add st.esp b.esp_qty
  let l := Aeneas.Std.core.num.U8.saturating_add st.lat b.lat_qty
  let c := Aeneas.Std.core.num.U8.saturating_add st.coc b.coc_qty
  exact ⟨{ esp := e, lat := l, coc := c },
         by simp only [e, l, c, Aeneas.Std.lift, Aeneas.Std.bind_ok], rfl, rfl, rfl⟩

/-- **THEOREM 3 (Totality, No Free Drinks, Exact Stock Conservation & Dynamic Withdrawal
    on Real Rust `dispenser_vend`)**:
    Single master characterization over EVERY `st`, EVERY `credit : U32`, and EVERY `drink`! -/
theorem rust_dispenser_vend_spec
    (st : coffee_aeneas_core.DispenserState) (credit : Aeneas.Std.U32)
    (drink : coffee_aeneas_core.CoreDrink) :
    ∃ (out : coffee_aeneas_core.VendOutcome) (st' : coffee_aeneas_core.DispenserState),
      coffee_aeneas_core.dispenser_vend st credit drink = Aeneas.Std.Result.ok (out, st') ∧
      out.source = .Dispenser ∧
      (out.vended = true →
        credit ≥ priceVal drink ∧
        out.charged_cents = priceVal drink ∧
        stockVal st drink > 0 ∧
        stockVal st' drink + 1 = stockVal st drink ∧
        (∀ other, other ≠ drink → stockVal st' other = stockVal st other)) ∧
      (out.vended = false →
        st' = st ∧ out.charged_cents = 0#u32) ∧
      (out.offers.esp = true ↔ st'.esp.val > 0) ∧
      (out.offers.lat = true ↔ st'.lat.val > 0) ∧
      (out.offers.coc = true ↔ st'.coc.val > 0) := by
  unfold coffee_aeneas_core.dispenser_vend coffee_aeneas_core.drink_price
  cases drink with
  | Espresso =>
    by_cases hcr : credit ≥ 100#u32
    · by_cases hst : st.esp > 0#u8
      · let st1 : coffee_aeneas_core.DispenserState :=
          { esp := Aeneas.Std.core.num.U8.saturating_sub st.esp 1#u8, lat := st.lat, coc := st.coc }
        let out1 : coffee_aeneas_core.VendOutcome :=
          { source := .Dispenser, vended := true, charged_cents := 100#u32
            offers := { esp := decide (st1.esp > 0#u8), lat := decide (st1.lat > 0#u8),
                        coc := decide (st1.coc > 0#u8) } }
        refine ⟨out1, st1, ?_, rfl, ?_, ?_, u8_gt_zero_iff st1.esp, u8_gt_zero_iff st1.lat, u8_gt_zero_iff st1.coc⟩
        · simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift, hcr, hst, ↓reduceIte]
          simp [out1, st1]
        · intro _
          have hpos : st.esp.val > 0 := by simpa [gt_iff_lt, Aeneas.Std.UScalar.lt_equiv] using hst
          refine ⟨hcr, rfl, hpos, u8_sat_sub_one st.esp hpos, ?_⟩
          intro other hne
          cases other with
          | Espresso => exact absurd rfl hne
          | Latte => rfl
          | Cocoa => rfl
        · intro h; cases h
      · let out1 : coffee_aeneas_core.VendOutcome :=
          { source := .Dispenser, vended := false, charged_cents := 0#u32
            offers := { esp := decide (st.esp > 0#u8), lat := decide (st.lat > 0#u8),
                        coc := decide (st.coc > 0#u8) } }
        refine ⟨out1, st, ?_, rfl, ?_, ?_, u8_gt_zero_iff st.esp, u8_gt_zero_iff st.lat, u8_gt_zero_iff st.coc⟩
        · simp only [Aeneas.Std.bind_ok, hcr, hst, ↓reduceIte]
          simp [out1]
        · intro h; cases h
        · intro _; exact ⟨rfl, rfl⟩
    · let out1 : coffee_aeneas_core.VendOutcome :=
        { source := .Dispenser, vended := false, charged_cents := 0#u32
          offers := { esp := decide (st.esp > 0#u8), lat := decide (st.lat > 0#u8),
                      coc := decide (st.coc > 0#u8) } }
      refine ⟨out1, st, ?_, rfl, ?_, ?_, u8_gt_zero_iff st.esp, u8_gt_zero_iff st.lat, u8_gt_zero_iff st.coc⟩
      · simp only [Aeneas.Std.bind_ok, hcr, ↓reduceIte]
        rfl
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl⟩
  | Latte =>
    by_cases hcr : credit ≥ 150#u32
    · by_cases hst : st.lat > 0#u8
      · let st1 : coffee_aeneas_core.DispenserState :=
          { esp := st.esp, lat := Aeneas.Std.core.num.U8.saturating_sub st.lat 1#u8, coc := st.coc }
        let out1 : coffee_aeneas_core.VendOutcome :=
          { source := .Dispenser, vended := true, charged_cents := 150#u32
            offers := { esp := decide (st1.esp > 0#u8), lat := decide (st1.lat > 0#u8),
                        coc := decide (st1.coc > 0#u8) } }
        refine ⟨out1, st1, ?_, rfl, ?_, ?_, u8_gt_zero_iff st1.esp, u8_gt_zero_iff st1.lat, u8_gt_zero_iff st1.coc⟩
        · simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift, hcr, hst, ↓reduceIte]
          simp [out1, st1]
        · intro _
          have hpos : st.lat.val > 0 := by simpa [gt_iff_lt, Aeneas.Std.UScalar.lt_equiv] using hst
          refine ⟨hcr, rfl, hpos, u8_sat_sub_one st.lat hpos, ?_⟩
          intro other hne
          cases other with
          | Espresso => rfl
          | Latte => exact absurd rfl hne
          | Cocoa => rfl
        · intro h; cases h
      · let out1 : coffee_aeneas_core.VendOutcome :=
          { source := .Dispenser, vended := false, charged_cents := 0#u32
            offers := { esp := decide (st.esp > 0#u8), lat := decide (st.lat > 0#u8),
                        coc := decide (st.coc > 0#u8) } }
        refine ⟨out1, st, ?_, rfl, ?_, ?_, u8_gt_zero_iff st.esp, u8_gt_zero_iff st.lat, u8_gt_zero_iff st.coc⟩
        · simp only [Aeneas.Std.bind_ok, hcr, hst, ↓reduceIte]
          simp [out1]
        · intro h; cases h
        · intro _; exact ⟨rfl, rfl⟩
    · let out1 : coffee_aeneas_core.VendOutcome :=
        { source := .Dispenser, vended := false, charged_cents := 0#u32
          offers := { esp := decide (st.esp > 0#u8), lat := decide (st.lat > 0#u8),
                      coc := decide (st.coc > 0#u8) } }
      refine ⟨out1, st, ?_, rfl, ?_, ?_, u8_gt_zero_iff st.esp, u8_gt_zero_iff st.lat, u8_gt_zero_iff st.coc⟩
      · simp only [Aeneas.Std.bind_ok, hcr, ↓reduceIte]
        rfl
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl⟩
  | Cocoa =>
    by_cases hcr : credit ≥ 120#u32
    · by_cases hst : st.coc > 0#u8
      · let st1 : coffee_aeneas_core.DispenserState :=
          { esp := st.esp, lat := st.lat, coc := Aeneas.Std.core.num.U8.saturating_sub st.coc 1#u8 }
        let out1 : coffee_aeneas_core.VendOutcome :=
          { source := .Dispenser, vended := true, charged_cents := 120#u32
            offers := { esp := decide (st1.esp > 0#u8), lat := decide (st1.lat > 0#u8),
                        coc := decide (st1.coc > 0#u8) } }
        refine ⟨out1, st1, ?_, rfl, ?_, ?_, u8_gt_zero_iff st1.esp, u8_gt_zero_iff st1.lat, u8_gt_zero_iff st1.coc⟩
        · simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift, hcr, hst, ↓reduceIte]
          simp [out1, st1]
        · intro _
          have hpos : st.coc.val > 0 := by simpa [gt_iff_lt, Aeneas.Std.UScalar.lt_equiv] using hst
          refine ⟨hcr, rfl, hpos, u8_sat_sub_one st.coc hpos, ?_⟩
          intro other hne
          cases other with
          | Espresso => rfl
          | Latte => rfl
          | Cocoa => exact absurd rfl hne
        · intro h; cases h
      · let out1 : coffee_aeneas_core.VendOutcome :=
          { source := .Dispenser, vended := false, charged_cents := 0#u32
            offers := { esp := decide (st.esp > 0#u8), lat := decide (st.lat > 0#u8),
                        coc := decide (st.coc > 0#u8) } }
        refine ⟨out1, st, ?_, rfl, ?_, ?_, u8_gt_zero_iff st.esp, u8_gt_zero_iff st.lat, u8_gt_zero_iff st.coc⟩
        · simp only [Aeneas.Std.bind_ok, hcr, hst, ↓reduceIte]
          simp [out1]
        · intro h; cases h
        · intro _; exact ⟨rfl, rfl⟩
    · let out1 : coffee_aeneas_core.VendOutcome :=
        { source := .Dispenser, vended := false, charged_cents := 0#u32
          offers := { esp := decide (st.esp > 0#u8), lat := decide (st.lat > 0#u8),
                      coc := decide (st.coc > 0#u8) } }
      refine ⟨out1, st, ?_, rfl, ?_, ?_, u8_gt_zero_iff st.esp, u8_gt_zero_iff st.lat, u8_gt_zero_iff st.coc⟩
      · simp only [Aeneas.Std.bind_ok, hcr, ↓reduceIte]
        rfl
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl⟩

/-- **COROLLARY 4 (No Free Drinks on Real Rust MIR)**. -/
theorem rust_no_free_drinks
    (st st' : coffee_aeneas_core.DispenserState) (credit : Aeneas.Std.U32)
    (drink : coffee_aeneas_core.CoreDrink) (out : coffee_aeneas_core.VendOutcome)
    (hok : coffee_aeneas_core.dispenser_vend st credit drink = Aeneas.Std.Result.ok (out, st'))
    (hv : out.vended = true) :
    credit ≥ priceVal drink ∧ out.charged_cents = priceVal drink := by
  rcases rust_dispenser_vend_spec st credit drink with ⟨out', st'', hok', _, hvend, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  exact ⟨(hvend hv).1, (hvend hv).2.1⟩

/-- **COROLLARY 5 (Exact Stock Conservation on Real Rust MIR)**. -/
theorem rust_exact_stock_conservation
    (st st' : coffee_aeneas_core.DispenserState) (credit : Aeneas.Std.U32)
    (drink : coffee_aeneas_core.CoreDrink) (out : coffee_aeneas_core.VendOutcome)
    (hok : coffee_aeneas_core.dispenser_vend st credit drink = Aeneas.Std.Result.ok (out, st'))
    (hv : out.vended = true) :
    stockVal st' drink + 1 = stockVal st drink ∧
    (∀ other, other ≠ drink → stockVal st' other = stockVal st other) := by
  rcases rust_dispenser_vend_spec st credit drink with ⟨out', st'', hok', _, hvend, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  exact ⟨(hvend hv).2.2.2.1, (hvend hv).2.2.2.2⟩

theorem rust_dispenser_vend_source
    (st st' : coffee_aeneas_core.DispenserState) (credit : Aeneas.Std.U32)
    (drink : coffee_aeneas_core.CoreDrink) (out : coffee_aeneas_core.VendOutcome)
    (hok : coffee_aeneas_core.dispenser_vend st credit drink = Aeneas.Std.Result.ok (out, st')) :
    out.source = .Dispenser := by
  rcases rust_dispenser_vend_spec st credit drink with ⟨out', st'', hok', hsrc, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  exact hsrc

def dispenserRustLocalStep :
    LocalStep CoffeeAgent CoffeeBody CoffeeCond coffee_aeneas_core.DispenserState :=
  fun state _fs nextState δ =>
    ∃ (credit : Aeneas.Std.U32) (drink : coffee_aeneas_core.CoreDrink)
      (out : coffee_aeneas_core.VendOutcome),
      coffee_aeneas_core.dispenser_vend state credit drink = Aeneas.Std.Result.ok (out, nextState) ∧
      δ = { emitted := outcomeToDirs drink out, withdrawn := [] }

/-- **THEOREM 6 (6-Layer `FullAutonomy` on Real Rust `dispenser_vend` MIR)**. -/
theorem full_autonomy {E : Type} :
    FullAutonomy .dispenser (dispenserRustLocalStep.toAgentStep (E := E) .dispenser) :=
  localStep_fullAutonomy .dispenser dispenserRustLocalStep (by
    rintro s fs s' δ ⟨credit, drink, out, hok, rfl⟩
    have hsrc := rust_dispenser_vend_source s s' credit drink out hok
    refine ⟨?_, (fun _ h => nomatch h)⟩
    intro d hd
    unfold outcomeToDirs at hd
    split at hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp only [hsrc, toBaugrAgent]
    · exact nomatch hd)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .dispenser
    [ { source := .dispenser, kind := .accept, body := .credit 0, cond := none
        target := [.coinBox], scope := [.dispenser, .coinBox, .display] }
    , { source := .dispenser, kind := .offer, body := .drinkOffer .espresso
        cond := some .creditRequired, target := [.stdin]
        scope := [.dispenser, .stdin, .display] }
    , { source := .dispenser, kind := .offer, body := .drinkOffer .latte
        cond := some .creditRequired, target := [.stdin]
        scope := [.dispenser, .stdin, .display] }
    , { source := .dispenser, kind := .offer, body := .drinkOffer .cocoa
        cond := some .creditRequired, target := [.stdin]
        scope := [.dispenser, .stdin, .display] }
    , { source := .dispenser, kind := .impose, body := .deduct 0, cond := none
        target := [.coinBox], scope := [.dispenser, .coinBox, .display] } ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

#print axioms rust_offers_drink_iff
#print axioms rust_dispenser_restock_total
#print axioms rust_dispenser_vend_spec
#print axioms rust_no_free_drinks
#print axioms rust_exact_stock_conservation
#print axioms full_autonomy

end CoffeeV2.Dispenser
