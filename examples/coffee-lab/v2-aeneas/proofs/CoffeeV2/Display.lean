/-
  CoffeeV2.Display — Per-Agent Formal Proof over Real Rust MIR (`display_step`)
  Proves panic-freedom, monotonic saturating sequence number, PASSIVE NON-TARGETING
  (Display NEVER targets any machine peer — ONLY `Stdout`), 6-layer `FullAutonomy`,
  and static Baugr properties.
-/
import Aeneas
import Baugr
import CoffeeAeneasCore
import CoffeeV2.Types

set_option maxHeartbeats 1000000

namespace CoffeeV2.Display

open Baugr CoffeeV2

def frameToDir (f : coffee_aeneas_core.FrameOffer) : CoffeeDir :=
  { source := toBaugrAgent f.source
    kind   := toBaugrKind f.kind
    body   := .frame f.seq.val
    cond   := none
    target := [toBaugrAgent f.target]
    scope  := [toBaugrAgent f.source, toBaugrAgent f.target] }

/-- **THEOREM 1 (Totality & Passive Non-Targeting on Real Rust `display_step`)**:
    For EVERY `st : DisplayState`, `display_step` NEVER panics, emits `.Offer` from
    `.Display` targeting ONLY `.Stdout` (NEVER any internal machine peer or `.Stdin`),
    and updates `seq` monotonically via saturating addition. -/
theorem rust_display_step_total (st : coffee_aeneas_core.DisplayState) :
    ∃ (f : coffee_aeneas_core.FrameOffer) (st' : coffee_aeneas_core.DisplayState),
      coffee_aeneas_core.display_step st = Aeneas.Std.Result.ok (f, st') ∧
      f.source = .Display ∧ f.kind = .Offer ∧ f.target = .Stdout ∧
      f.seq = st'.seq ∧
      st'.seq = Aeneas.Std.core.num.U64.saturating_add st.seq 1#u64 ∧
      (frameToDir f).SelfScoped ∧ (frameToDir f).CooperativeScope := by
  unfold coffee_aeneas_core.display_step
  let s := Aeneas.Std.core.num.U64.saturating_add st.seq 1#u64
  refine ⟨{ source := .Display, kind := .Offer, target := .Stdout, seq := s },
          { seq := s }, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [s, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  · simp [frameToDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]

/-- **THEOREM 2 (Strict Non-Interference / Passive Observer Guarantee)**. -/
theorem rust_display_never_targets_machine
    (st st' : coffee_aeneas_core.DisplayState) (f : coffee_aeneas_core.FrameOffer)
    (hok : coffee_aeneas_core.display_step st = Aeneas.Std.Result.ok (f, st')) :
    f.target ≠ .Restocker ∧ f.target ≠ .CoinBox ∧
    f.target ≠ .Dispenser ∧ f.target ≠ .Display ∧ f.target ≠ .Stdin := by
  rcases rust_display_step_total st with ⟨f', st'', hok', _, _, htgt, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, _⟩
  rw [htgt]
  exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
         (fun h => nomatch h), (fun h => nomatch h)⟩

theorem rust_display_step_source
    (st st' : coffee_aeneas_core.DisplayState) (f : coffee_aeneas_core.FrameOffer)
    (hok : coffee_aeneas_core.display_step st = Aeneas.Std.Result.ok (f, st')) :
    (frameToDir f).source = .display := by
  rcases rust_display_step_total st with ⟨f', st'', hok', hsrc, _⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, _⟩
  simp only [frameToDir, hsrc, toBaugrAgent]

def displayRustLocalStep :
    LocalStep CoffeeAgent CoffeeBody CoffeeCond coffee_aeneas_core.DisplayState :=
  fun state _fs nextState δ =>
    ∃ f : coffee_aeneas_core.FrameOffer,
      coffee_aeneas_core.display_step state = Aeneas.Std.Result.ok (f, nextState) ∧
      δ = { emitted := [frameToDir f], withdrawn := [] }

/-- **THEOREM 3 (6-Layer `FullAutonomy` on Real Rust `display_step` MIR)**. -/
theorem full_autonomy {E : Type} :
    FullAutonomy .display (displayRustLocalStep.toAgentStep (E := E) .display) :=
  localStep_fullAutonomy .display displayRustLocalStep (by
    rintro s fs s' δ ⟨f, hok, rfl⟩
    have hsrc := rust_display_step_source s s' f hok
    exact ⟨by intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact hsrc,
           (fun _ h => nomatch h)⟩)

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .display
    [ { source := .display, kind := .offer, body := .frame 0, cond := none
        target := [.stdout], scope := [.display, .stdout] } ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

#print axioms rust_display_step_total
#print axioms rust_display_never_targets_machine
#print axioms full_autonomy

end CoffeeV2.Display
