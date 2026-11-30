namespace Coffee.CoinBox

open Baugr Coffee

def toBaugrAgent : coin_box_core.CoreAgent → CoffeeAgent
  | .Restocker => .restocker
  | .CoinBox   => .coinBox
  | .Dispenser => .dispenser
  | .Display   => .display
  | .Stdin     => .stdin
  | .Stdout    => .stdout

def toBaugrKind : coin_box_core.CoreDirKind → DirKind
  | .Offer  => .offer
  | .Accept => .accept
  | .Impose => .impose

def toBaugrDir (e : coin_box_core.EmittedCredit) : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := toBaugrAgent e.source
    kind   := toBaugrKind e.kind
    body   := .credit e.cents.val
    cond   := none
    target := [toBaugrAgent e.target]
    scope  := [toBaugrAgent e.source, toBaugrAgent e.target, .display] }

/-- **THEOREM 1 (Totality / Panic-Freedom of Real Rust MIR)**:
    For EVERY `state : CoinBoxState` and EVERY `ev : CoinEvent`, the actual Rust function
    `coin_box_core.coin_box_step` NEVER panics, NEVER overflows, and ALWAYS returns `.ok`
    with `(toBaugrDir emitted).source = .coinBox`, `SelfScoped`, and `CooperativeScope`! -/
theorem rust_coin_box_step_total
    (state : coin_box_core.CoinBoxState) (ev : coin_box_core.CoinEvent) :
    ∃ (emitted : coin_box_core.EmittedCredit) (nextState : coin_box_core.CoinBoxState),
      coin_box_core.coin_box_step state ev = .ok (emitted, nextState) ∧
      (toBaugrDir emitted).source = .coinBox ∧
      (toBaugrDir emitted).SelfScoped ∧
      (toBaugrDir emitted).CooperativeScope := by
  unfold coin_box_core.coin_box_step
  cases ev with
  | InsertCoin amt =>
    refine ⟨{ source := .CoinBox, kind := .Offer,
              cents := Aeneas.Std.core.num.U32.saturating_add state.cents amt,
              target := .Dispenser },
            { cents := Aeneas.Std.core.num.U32.saturating_add state.cents amt }, ?_, ?_⟩
    · simp [Aeneas.Std.lift]
    · simp [toBaugrDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]
  | Deduct amt =>
    refine ⟨{ source := .CoinBox, kind := .Offer,
              cents := Aeneas.Std.core.num.U32.saturating_sub state.cents amt,
              target := .Dispenser },
            { cents := Aeneas.Std.core.num.U32.saturating_sub state.cents amt }, ?_, ?_⟩
    · simp [Aeneas.Std.lift]
    · simp [toBaugrDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]
  | Other =>
    refine ⟨{ source := .CoinBox, kind := .Offer, cents := state.cents, target := .Dispenser },
            state, rfl, ?_⟩
    simp [toBaugrDir, toBaugrAgent, Directional.SelfScoped, Directional.CooperativeScope]

/-- **THEOREM 2 (Adherence of Every Real Rust Output)**:
    Whenever `coin_box_core.coin_box_step state ev = .ok (emitted, nextState)`,
    the emitted directional has `source = .coinBox` (A1), `SelfScoped`, and `CooperativeScope`. -/
theorem rust_coin_box_step_adheres
    (state : coin_box_core.CoinBoxState) (ev : coin_box_core.CoinEvent)
    (emitted : coin_box_core.EmittedCredit) (nextState : coin_box_core.CoinBoxState)
    (hok : coin_box_core.coin_box_step state ev = .ok (emitted, nextState)) :
    (toBaugrDir emitted).source = .coinBox ∧
    (toBaugrDir emitted).SelfScoped ∧
    (toBaugrDir emitted).CooperativeScope := by
  rcases rust_coin_box_step_total state ev with ⟨e', s', hok', hadh⟩
  rw [hok'] at hok
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, _⟩
  exact hadh

/-- `Baugr.LocalStep` backed directly by the real Aeneas-translated Rust `coin_box_step`! -/
def coinBoxRustLocalStep : LocalStep CoffeeAgent CoffeeBody CoffeeCond coin_box_core.CoinBoxState :=
  fun state _fs nextState δ =>
    ∃ (ev : coin_box_core.CoinEvent) (emitted : coin_box_core.EmittedCredit),
      coin_box_core.coin_box_step state ev = .ok (emitted, nextState) ∧
      δ = { emitted := [toBaugrDir emitted], withdrawn := [] }

/-- **THEOREM 3 (Real Rust MIR → Full 6-Layer `FullAutonomy`)**:
    Proves ALL 6 autonomy layers (`A1`–`A6`) directly on the Aeneas-translated Rust function! -/
theorem full_autonomy {E : Type} :
    FullAutonomy .coinBox (coinBoxRustLocalStep.toAgentStep (E := E) .coinBox) :=
  localStep_fullAutonomy .coinBox coinBoxRustLocalStep (by
    rintro s fs s' δ ⟨ev, emitted, hok, rfl⟩
    have hadh := rust_coin_box_step_adheres s ev emitted s' hok
    exact ⟨by intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact hadh.1,
           (fun _ h => nomatch h)⟩)

-- Canonical 1-file-per-agent Baugr interface (100% compatible with Option D superagents!)
def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .coinBox
  [ { source := .coinBox, kind := .offer, body := .credit 0, cond := none
      target := [.dispenser], scope := [.coinBox, .dispenser, .display] }
  ]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

#print axioms rust_coin_box_step_total
#print axioms rust_coin_box_step_adheres
#print axioms full_autonomy

end Coffee.CoinBox
