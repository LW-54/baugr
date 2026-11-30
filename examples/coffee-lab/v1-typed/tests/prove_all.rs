//! Extreme verification test harness for Implementation 1 (`coffee-typed`).
//!
//! Emits strictly 1 independent composable `.lean` proof per agent (even though all 6 Rust agents
//! live in a single `src/machine.rs`!), plus `CoffeeMachine.lean` & `CoffeeWorld.lean` proving:
//!   - All 5 static & all 3 relational/emergent theorems (`O(1)` composed!)
//!   - Valency & passive-observer non-hijacking (`Display` bindingDegree = 0 on `+credit`/`+drink`)
//!   - Observer coarse-graining `directoryOf` Reduction Law
//!   - Live multi-seed randomized simulation verifying `(+drink) ∈ active ↔ stock > 0` AND
//!     emitting independent per-run Lean 4 trace proofs!

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use coffee_typed::machine::{
    AgentEnvelope, Cmd, CoffeeAgent, CoffeeBody, CoffeeCond, CoffeeSystem, CoinBoxRole,
    DispenserRole, DisplayRole, Drink, RestockerRole, StdinRole, StdoutRole,
};
use coffee_typed::port::{DirKind, LeanRepr, TraceAction, TraceEvent};

fn write_agent_lean<R: AgentEnvelope>(dir: &Path) {
    let dirs = R::envelope();
    let mut block = String::new();
    for (i, d) in dirs.iter().enumerate() {
        let p = if i == 0 { "  [ " } else { "  , " };
        let _ = writeln!(block, "{p}{}", d.to_lean());
    }
    block.push_str("  ]\n");

    let src = format!(
        "\
import Baugr
import TypedCoffee.Types

namespace TypedCoffee.{m}
open Baugr TypedCoffee

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic {id}
{block}
baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end TypedCoffee.{m}
",
        m = R::LEAN_MODULE,
        id = R::ID.to_lean(),
    );
    assert!(fs::write(dir.join(format!("{}.lean", R::LEAN_MODULE)), src).is_ok());
}

fn write_trace_lean(
    path: &Path,
    name: &str,
    trace: &[TraceEvent<CoffeeAgent, CoffeeBody, CoffeeCond>],
) {
    let mut evs = String::new();
    for (i, ev) in trace.iter().enumerate() {
        let p = if i == 0 { "  [ " } else { "  , " };
        let act = match &ev.action {
            TraceAction::Emit(d) => format!(".emit {}", d.to_lean()),
            TraceAction::Withdraw(d) => format!(".withdraw {}", d.to_lean()),
            TraceAction::Observe(d) => format!(".observe {}", d.to_lean()),
            TraceAction::Act => ".act".to_string(),
        };
        let _ = writeln!(
            evs,
            "{p}{{ step := {}, actor := {}, action := {act} }}",
            ev.step,
            ev.actor.to_lean()
        );
    }
    evs.push_str("  ]\n");

    let src = format!(
        "\
import Baugr
import TypedCoffee.Types

namespace TypedCoffee.Traces.{name}
set_option maxRecDepth 8192
open Baugr TypedCoffee

def tr : Trace CoffeeAgent CoffeeBody CoffeeCond :=
{evs}
baugr_prove_trace tr

def snap := snapshotAgent [.restocker, .coinBox, .dispenser, .display, .stdin, .stdout] tr
baugr_prove snap

end TypedCoffee.Traces.{name}
"
    );
    assert!(fs::write(path, src).is_ok());
}

#[test]
fn generate_and_check_all_invariants_and_traces() {
    let out = PathBuf::from(
        std::env::var("TYPED_LEAN_OUT").unwrap_or_else(|_| "/tmp/coffee_lab_v1".to_string()),
    );
    let pkg = out.join("TypedCoffee");
    let traces_dir = out.join("traces");
    assert!(fs::create_dir_all(&pkg).is_ok());
    assert!(fs::create_dir_all(&traces_dir).is_ok());

    let baugr_lean = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../lean")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from("../../../lean"));

    assert!(
        fs::write(
            out.join("lakefile.toml"),
            format!(
                "name = \"typed_coffee\"\nversion = \"0.1.0\"\n\n[[require]]\nname = \"baugr\"\npath = \"{}\"\n\n[[lean_lib]]\nname = \"TypedCoffee\"\n",
                baugr_lean.display()
            )
        )
        .is_ok()
    );
    assert!(fs::write(pkg.join("Types.lean"), TYPES_LEAN).is_ok());

    write_agent_lean::<RestockerRole>(&pkg);
    write_agent_lean::<CoinBoxRole>(&pkg);
    write_agent_lean::<DispenserRole>(&pkg);
    write_agent_lean::<DisplayRole>(&pkg);
    write_agent_lean::<StdinRole>(&pkg);
    write_agent_lean::<StdoutRole>(&pkg);
    assert!(fs::write(pkg.join("CoffeeMachine.lean"), MACHINE_LEAN).is_ok());
    assert!(fs::write(pkg.join("CoffeeWorld.lean"), WORLD_LEAN).is_ok());

    // Multi-seed behavioral property test: verify dynamic withdrawal `(+drink) ∈ active ↔ stock > 0`
    // across 3 seeds and emit independent Lean 4 trace proofs!
    for seed in [1_u64, 42, 99] {
        let mut sys = CoffeeSystem::new(seed, true);
        let _ = sys.settle();
        let cmds = [
            Cmd::Coin(500),
            Cmd::Order(Drink::Espresso),
            Cmd::Order(Drink::Espresso),
            Cmd::Order(Drink::Espresso),
            Cmd::Order(Drink::Latte),
            Cmd::Restock,
            Cmd::Order(Drink::Cocoa),
        ];
        for cmd in cmds {
            sys.input(cmd);
            let _ = sys.settle();
            for drink in Drink::ALL {
                let has_offer = sys.medium.active().iter().any(|d| {
                    d.source == CoffeeAgent::Dispenser
                        && d.kind == DirKind::Offer
                        && d.body == CoffeeBody::DrinkOffer(drink)
                });
                assert_eq!(
                    has_offer,
                    sys.dispenser.stock_of(drink) > 0,
                    "dynamic withdrawal invariant violated for {drink:?} (seed={seed})"
                );
            }
        }
        write_trace_lean(
            &traces_dir.join(format!("seed_{seed}.lean")),
            &format!("Seed{seed}"),
            sys.medium.trace(),
        );
    }
}

const TYPES_LEAN: &str = r"import Baugr
namespace TypedCoffee
open Baugr

inductive CoffeeAgent where
  | restocker | coinBox | dispenser | display | stdin | stdout
  deriving DecidableEq, Repr

inductive Drink where
  | espresso | latte | cocoa
  deriving DecidableEq, Repr

inductive CoffeeBody where
  | stock (drink : Drink) (qty : Nat)
  | coin (cents : Nat)
  | credit (cents : Nat)
  | deduct (cents : Nat)
  | drinkOffer (drink : Drink)
  | vended (drink : Drink)
  | restockReq
  | frame (seq : Nat)
  deriving DecidableEq, Repr

inductive CoffeeCond where
  | creditRequired
  deriving DecidableEq, Repr

def coffeeCompat : CoffeeBody → CoffeeBody → Prop
  | .credit _,      .credit _      => True
  | .drinkOffer d₁, .drinkOffer d₂ => d₁ = d₂
  | .vended d₁,     .vended d₂     => d₁ = d₂
  | .frame _,       .frame _       => True
  | _,              _              => False

instance (b₁ b₂ : CoffeeBody) : Decidable (coffeeCompat b₁ b₂) := by
  unfold coffeeCompat; cases b₁ <;> cases b₂ <;> infer_instance

def coffeeCompatBool (b₁ b₂ : CoffeeBody) : Bool := decide (coffeeCompat b₁ b₂)

def coffeeSatisfies : CoffeeBody → CoffeeCond → Prop
  | .credit _, .creditRequired => True
  | _,         _               => False

instance (b : CoffeeBody) (c : CoffeeCond) : Decidable (coffeeSatisfies b c) := by
  unfold coffeeSatisfies; cases b <;> cases c <;> infer_instance

end TypedCoffee
";

const MACHINE_LEAN: &str = r"import Baugr
import TypedCoffee.Types
import TypedCoffee.CoinBox
import TypedCoffee.Dispenser
import TypedCoffee.Display

namespace TypedCoffee.CoffeeMachine
open Baugr TypedCoffee

def stage1 := Agent.compose CoinBox.agent Dispenser.agent
def agent  := Agent.compose stage1 Display.agent

baugr_prove_compose stage1 from CoinBox.agent + Dispenser.agent
baugr_prove_compose agent  from stage1        + Display.agent
baugr_prove_compose_rel stage1 from CoinBox.agent + Dispenser.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel agent  from stage1        + Display.agent   compat coffeeCompat satisfies coffeeSatisfies

-- Valency & Passive-Observer Non-Hijacking:
-- CoinBox's `+credit` has exclusive valency 1 (binds ONLY to Dispenser, NEVER to passive Display)!
theorem credit_offer_exclusive :
    ∀ d ∈ CoinBox.agent.dirs, IsExclusive coffeeCompatBool agent d := by decide

-- Display has binding degree 0 inside `CoffeeMachine` (only binds externally to Stdout)!
theorem display_passive_inside_machine :
    ∀ d ∈ Display.agent.dirs, bindingDegree coffeeCompatBool agent d = 0 := by decide

end TypedCoffee.CoffeeMachine
";

const WORLD_LEAN: &str = r"import Baugr
import TypedCoffee.Types
import TypedCoffee.Restocker
import TypedCoffee.CoffeeMachine
import TypedCoffee.Stdin
import TypedCoffee.Stdout

namespace TypedCoffee.CoffeeWorld
open Baugr TypedCoffee

def s1    := Agent.compose Restocker.agent CoffeeMachine.agent
def s2    := Agent.compose s1 Stdin.agent
def agent := Agent.compose s2 Stdout.agent

baugr_prove_compose s1    from Restocker.agent + CoffeeMachine.agent
baugr_prove_compose s2    from s1              + Stdin.agent
baugr_prove_compose agent from s2              + Stdout.agent
baugr_prove_compose_rel s1    from Restocker.agent + CoffeeMachine.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel s2    from s1              + Stdin.agent         compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel agent from s2              + Stdout.agent        compat coffeeCompat satisfies coffeeSatisfies

-- Exclusive valency on every drink offer (`+drink#1`: each drink binds exclusively to Stdin)!
theorem espresso_offer_exclusive :
    ∀ d ∈ Dispenser.agent.dirs,
      d.body = .drinkOffer .espresso → IsExclusive coffeeCompatBool agent d := by decide

-- Observer coarse-graining: `{CoinBox, Dispenser, Display}` -> `machine`
inductive Coarse where | restocker | machine | terminal deriving DecidableEq, Repr
def zoom : CoffeeAgent → Coarse
  | .restocker => .restocker
  | .coinBox | .dispenser | .display => .machine
  | .stdin | .stdout => .terminal

theorem credit_is_strictly_interior :
    ∀ d ∈ CoinBox.agent.dirs, d ∈ (directoryOf zoom agent).interiorDirs := by decide

theorem display_frame_is_exterior :
    ∀ d ∈ Display.agent.dirs, d ∈ (directoryOf zoom agent).exteriorDirs := by decide

end TypedCoffee.CoffeeWorld
";
