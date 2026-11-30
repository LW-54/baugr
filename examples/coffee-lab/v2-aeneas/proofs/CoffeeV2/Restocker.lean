/-
  CoffeeV2.Restocker — Per-Agent Formal Proof over Real Rust MIR (`restocker_step`)
  Proves panic-freedom (zero shift/div-by-zero panics), stock quantity bounds `[1, 3]`,
  source/target/kind adherence, 6-layer `FullAutonomy`, and static Baugr properties.
-/
import Aeneas
import Baugr
import CoffeeAeneasCore
import CoffeeV2.Types

set_option maxHeartbeats 1000000

namespace CoffeeV2.Restocker

open Baugr CoffeeV2

def batchToDirs (b : coffee_aeneas_core.RestockBatch) : List CoffeeDir :=
  [ { source := toBaugrAgent b.source, kind := toBaugrKind b.kind
      body := .stock .espresso b.esp_qty.val, cond := none
      target := [toBaugrAgent b.target]
      scope := [toBaugrAgent b.source, toBaugrAgent b.target, .display] }
  , { source := toBaugrAgent b.source, kind := toBaugrKind b.kind
      body := .stock .latte b.lat_qty.val, cond := none
      target := [toBaugrAgent b.target]
      scope := [toBaugrAgent b.source, toBaugrAgent b.target, .display] }
  , { source := toBaugrAgent b.source, kind := toBaugrKind b.kind
      body := .stock .cocoa b.coc_qty.val, cond := none
      target := [toBaugrAgent b.target]
      scope := [toBaugrAgent b.source, toBaugrAgent b.target, .display] } ]

private theorem shl13_ok (a : Aeneas.Std.U64) :
    (a <<< 13#i32) = Aeneas.Std.Result.ok ⟨a.bv.shiftLeft 13⟩ := rfl

private theorem shr7_ok (a : Aeneas.Std.U64) :
    (a >>> 7#i32) = Aeneas.Std.Result.ok ⟨a.bv.ushiftRight 7⟩ := rfl

private theorem shl17_ok (a : Aeneas.Std.U64) :
    (a <<< 17#i32) = Aeneas.Std.Result.ok ⟨a.bv.shiftLeft 17⟩ := rfl

private theorem rem3_ok (s : Aeneas.Std.U64) :
    (s % 3#u64) = Aeneas.Std.Result.ok ⟨BitVec.umod s.bv (3#u64).bv⟩ := rfl

/-- Helper: `next_seed` in Rust (`xorshift64`) NEVER panics for ANY `s : U64`. -/
theorem rust_next_seed_total (s : Aeneas.Std.U64) :
    ∃ s' : Aeneas.Std.U64, coffee_aeneas_core.next_seed s = Aeneas.Std.Result.ok s' := by
  unfold coffee_aeneas_core.next_seed
  by_cases h : s = 0#u64
  · simp only [h, ↓reduceIte, Aeneas.Std.bind_ok, Aeneas.Std.lift, shl13_ok, shr7_ok, shl17_ok]
    exact ⟨_, rfl⟩
  · simp only [h, ↓reduceIte, Aeneas.Std.bind_ok, Aeneas.Std.lift, shl13_ok, shr7_ok, shl17_ok]
    exact ⟨_, rfl⟩

/-- Helper: `qty_from_seed` in Rust NEVER panics and ALWAYS returns a quantity in `[1, 3]`. -/
theorem rust_qty_from_seed_bounds (s : Aeneas.Std.U64) :
    ∃ q : Aeneas.Std.U8, coffee_aeneas_core.qty_from_seed s = Aeneas.Std.Result.ok q ∧
      1 ≤ q.val ∧ q.val ≤ 3 := by
  unfold coffee_aeneas_core.qty_from_seed
  simp only [rem3_ok, Aeneas.Std.bind_ok]
  split
  · exact ⟨1#u8, rfl, by decide, by decide⟩
  · exact ⟨2#u8, rfl, by decide, by decide⟩
  · exact ⟨3#u8, rfl, by decide, by decide⟩

/-- **THEOREM 1 (Totality, Bounds & Adherence of Real Rust `restocker_step`)**:
    For EVERY `state : RestockerState`, `restocker_step` NEVER panics, emits a valid
    `RestockBatch` from `.Restocker` imposing on `.Dispenser`, and EVERY drink's restock
    quantity is strictly bounded in `[1, 3]`. -/
theorem rust_restocker_step_total (state : coffee_aeneas_core.RestockerState) :
    ∃ (b : coffee_aeneas_core.RestockBatch) (st' : coffee_aeneas_core.RestockerState),
      coffee_aeneas_core.restocker_step state = Aeneas.Std.Result.ok (b, st') ∧
      b.source = .Restocker ∧ b.kind = .Impose ∧ b.target = .Dispenser ∧
      (1 ≤ b.esp_qty.val ∧ b.esp_qty.val ≤ 3) ∧
      (1 ≤ b.lat_qty.val ∧ b.lat_qty.val ≤ 3) ∧
      (1 ≤ b.coc_qty.val ∧ b.coc_qty.val ≤ 3) := by
  unfold coffee_aeneas_core.restocker_step
  rcases rust_next_seed_total state.seed with ⟨s1, hs1⟩
  rcases rust_next_seed_total s1 with ⟨s2, hs2⟩
  rcases rust_next_seed_total s2 with ⟨s3, hs3⟩
  rcases rust_qty_from_seed_bounds s1 with ⟨q1, hq1, hq1_lo, hq1_hi⟩
  rcases rust_qty_from_seed_bounds s2 with ⟨q2, hq2, hq2_lo, hq2_hi⟩
  rcases rust_qty_from_seed_bounds s3 with ⟨q3, hq3, hq3_lo, hq3_hi⟩
  refine ⟨{ source := .Restocker, kind := .Impose, target := .Dispenser,
            esp_qty := q1, lat_qty := q2, coc_qty := q3 },
          { seed := s3 }, ?_, rfl, rfl, rfl,
          ⟨hq1_lo, hq1_hi⟩, ⟨hq2_lo, hq2_hi⟩, ⟨hq3_lo, hq3_hi⟩⟩
  simp only [hs1, hs2, hs3, hq1, hq2, hq3, Aeneas.Std.bind_ok]

theorem rust_restocker_step_source
    (state st' : coffee_aeneas_core.RestockerState) (b : coffee_aeneas_core.RestockBatch)
    (hok : coffee_aeneas_core.restocker_step state = Aeneas.Std.Result.ok (b, st')) :
    b.source = .Restocker := by
  rcases rust_restocker_step_total state with ⟨b', st'', hok', hsrc, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, _⟩
  exact hsrc

/-- `Baugr.LocalStep` backed directly by the real Rust `restocker_step` MIR! -/
def restockerRustLocalStep :
    LocalStep CoffeeAgent CoffeeBody CoffeeCond coffee_aeneas_core.RestockerState :=
  fun state _fs nextState δ =>
    ∃ b : coffee_aeneas_core.RestockBatch,
      coffee_aeneas_core.restocker_step state = Aeneas.Std.Result.ok (b, nextState) ∧
      δ = { emitted := batchToDirs b, withdrawn := [] }

/-- **THEOREM 2 (6-Layer `FullAutonomy` on Real Rust `restocker_step` MIR)**. -/
theorem full_autonomy {E : Type} :
    FullAutonomy .restocker (restockerRustLocalStep.toAgentStep (E := E) .restocker) :=
  localStep_fullAutonomy .restocker restockerRustLocalStep (by
    rintro s fs s' δ ⟨b, hok, rfl⟩
    have hsrc := rust_restocker_step_source s s' b hok
    refine ⟨?_, (fun _ h => nomatch h)⟩
    intro d hd
    simp only [batchToDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp only [hsrc, toBaugrAgent])

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .restocker
    [ { source := .restocker, kind := .impose, body := .stock .espresso 1, cond := none
        target := [.dispenser], scope := [.restocker, .dispenser, .display] }
    , { source := .restocker, kind := .impose, body := .stock .latte 1, cond := none
        target := [.dispenser], scope := [.restocker, .dispenser, .display] }
    , { source := .restocker, kind := .impose, body := .stock .cocoa 1, cond := none
        target := [.dispenser], scope := [.restocker, .dispenser, .display] } ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

#print axioms rust_restocker_step_total
#print axioms full_autonomy

end CoffeeV2.Restocker
