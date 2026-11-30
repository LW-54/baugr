//! Modular Lean 4 Emitter for `coffee`.
//!
//! Emits two cleanly separated artifact layers:
//!   1. **Static Modular Agent & Composition Proof Package** (`--emit-proofs <dir>`):
//!      - `lakefile.toml` referencing `baugr`
//!      - `Coffee/Types.lean` (shared types, compatibility, satisfaction, and dynamic envelope)
//!      - `Coffee/Agents/{Restocker,CoinBox,Dispenser,Display,Stdin,Stdout}.lean`
//!        (6 completely independent per-agent files, each proved locally via `baugr_prove`!)
//!      - `Coffee/World.lean` (imports all 6 independent `.olean`s, composes proofs in O(1)
//!        via `baugr_prove_compose`, and proves static trace-capability theorems!)
//!   2. **Independent Per-Run Trace Proof Files** (`--trace-out <file.lean>`):
//!      - Standalone `.lean` file per execution run importing `Baugr`, `Coffee.Types`, and
//!        `Coffee.World` — never modifying any agent file — verified independently!

use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use crate::adapter::{ToLeanExpr, TraceAction, TraceEvent, directional_to_lean};
use crate::domain::{CoffeeAgent, CoffeeBody, CoffeeCond};

/// Emits the complete modular per-agent + compositional Lean 4 proof project into `out_dir`.
pub fn emit_modular_proof_project(out_dir: &Path, baugr_lean_path: &Path) -> io::Result<()> {
    let agents_dir = out_dir.join("Coffee").join("Agents");
    fs::create_dir_all(&agents_dir)?;

    let baugr_path_str = baugr_lean_path.display();
    fs::write(
        out_dir.join("lakefile.toml"),
        format!(
            "\
name = \"coffee_proofs\"
version = \"0.1.0\"
defaultTargets = [\"Coffee\"]

[[require]]
name = \"baugr\"
path = \"{baugr_path_str}\"

[[lean_lib]]
name = \"Coffee\"
"
        ),
    )?;

    fs::write(out_dir.join("Coffee.lean"), "import Coffee.World\n")?;
    fs::write(out_dir.join("Coffee").join("Types.lean"), COFFEE_TYPES_LEAN)?;
    fs::write(agents_dir.join("Restocker.lean"), AGENT_RESTOCKER_LEAN)?;
    fs::write(agents_dir.join("CoinBox.lean"), AGENT_COINBOX_LEAN)?;
    fs::write(agents_dir.join("Dispenser.lean"), AGENT_DISPENSER_LEAN)?;
    fs::write(agents_dir.join("Display.lean"), AGENT_DISPLAY_LEAN)?;
    fs::write(agents_dir.join("Stdin.lean"), AGENT_STDIN_LEAN)?;
    fs::write(agents_dir.join("Stdout.lean"), AGENT_STDOUT_LEAN)?;
    fs::write(out_dir.join("Coffee").join("World.lean"), COFFEE_WORLD_LEAN)?;
    Ok(())
}

/// Emits an independent per-run Lean 4 trace verification file.
pub fn emit_independent_trace_file(
    path: &Path,
    run_name: &str,
    trace: &[TraceEvent<CoffeeAgent, CoffeeBody, CoffeeCond>],
) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }

    let mut events_src = String::new();
    for (idx, ev) in trace.iter().enumerate() {
        let prefix = if idx == 0 { "  [ " } else { "  , " };
        let action_str = match &ev.action {
            TraceAction::Emit(d) => format!(".emit {}", directional_to_lean(d)),
            TraceAction::Withdraw(d) => format!(".withdraw {}", directional_to_lean(d)),
            TraceAction::Observe(d) => format!(".observe {}", directional_to_lean(d)),
            TraceAction::Act => ".act".to_string(),
        };
        let _ = writeln!(
            events_src,
            "{prefix}{{ step := {}, actor := {}, action := {action_str} }}",
            ev.step,
            ev.actor.to_lean_expr(),
        );
    }
    if trace.is_empty() {
        events_src.push_str("  []\n");
    } else {
        events_src.push_str("  ]\n");
    }

    let content = format!(
        "\
/-
  Independent Post-Run Trace Proof: `{run_name}`
  Verified standalone against cached `Baugr` + `Coffee.Types` + `Coffee.World` `.olean`s!
-/
import Baugr
import Coffee.Types
import Coffee.World

namespace Coffee.Traces.{run_name}

set_option maxRecDepth 8192

open Baugr
open Coffee

def runTrace : Trace CoffeeAgent CoffeeBody CoffeeCond :=
{events_src}
-- 1. Automatic verification of all 7 runtime trace invariants (real kernel-checked theorems!)
baugr_prove_trace runTrace

-- 2. Discharge the static dynamic-envelope capability theorem for this concrete run!
theorem runTrace_within_envelope : TraceWithinEnvelope coffeeEnvelope runTrace := by
  decide

theorem runTrace_inherits_static_selfScoped : TraceSelfScoped runTrace :=
  (coffeeEnvelope_trace_capability runTrace runTrace_within_envelope).1

theorem runTrace_inherits_static_cooperativeScope : TraceCooperativeScope runTrace :=
  (coffeeEnvelope_trace_capability runTrace runTrace_within_envelope).2

-- 3. Project the post-run active promise snapshot back into a static `Agent` and prove it!
def postRunSnapshot : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  snapshotAgent [.restocker, .coinBox, .dispenser, .display, .stdin, .stdout] runTrace

baugr_prove postRunSnapshot

end Coffee.Traces.{run_name}
"
    );

    fs::write(path, content)
}

const COFFEE_TYPES_LEAN: &str = r"/-
  Coffee.Types — Shared Domain Types, Observer Relations & Dynamic Envelope Predicate
-/
import Baugr

namespace Coffee

open Baugr

inductive CoffeeAgent where
  | restocker
  | coinBox
  | dispenser
  | display
  | stdin
  | stdout
  deriving DecidableEq, Repr

inductive Drink where
  | espresso
  | latte
  | cocoa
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

/-- Observer-local body compatibility for bilateral promise bindings (`+b` meets `-b`). -/
def coffeeCompat : CoffeeBody → CoffeeBody → Prop
  | .credit _,      .credit _      => True
  | .drinkOffer d₁, .drinkOffer d₂ => d₁ = d₂
  | .vended _,      .vended _      => True
  | .frame _,       .frame _       => True
  | _,              _              => False

instance (b₁ b₂ : CoffeeBody) : Decidable (coffeeCompat b₁ b₂) := by
  unfold coffeeCompat
  cases b₁ <;> cases b₂ <;> infer_instance

/-- Observer-local condition satisfaction (`credit _` satisfies `.creditRequired`). -/
def coffeeSatisfies : CoffeeBody → CoffeeCond → Prop
  | .credit _, .creditRequired => True
  | _,         _               => False

instance (b : CoffeeBody) (c : CoffeeCond) : Decidable (coffeeSatisfies b c) := by
  unfold coffeeSatisfies
  cases b <;> cases c <;> infer_instance

/-- Dynamic static envelope admitting arbitrarily parameterized runtime promises
    (e.g., random stock quantities, varying coin balances, sequential ASCII frames)
    whenever they obey the coffee machine's cooperative scope & authorship discipline. -/
def coffeeEnvelope (d : Directional CoffeeAgent CoffeeBody CoffeeCond) : Prop :=
  d.CooperativeScope

instance (d : Directional CoffeeAgent CoffeeBody CoffeeCond) : Decidable (coffeeEnvelope d) :=
  inferInstanceAs (Decidable d.CooperativeScope)

end Coffee
";

const AGENT_RESTOCKER_LEAN: &str = r"/-
  Coffee.Agents.Restocker — Independent Modular Agent Proof
-/
import Baugr
import Coffee.Types

namespace Coffee.Agents.Restocker

open Baugr Coffee

def dStockEspresso : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .restocker, kind := .impose, body := .stock .espresso 2
    target := [.dispenser], scope := [.restocker, .dispenser] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .restocker [dStockEspresso]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end Coffee.Agents.Restocker
";

const AGENT_COINBOX_LEAN: &str = r"/-
  Coffee.Agents.CoinBox — Independent Modular Agent Proof (including `FullAutonomy`!)
-/
import Baugr
import Coffee.Types

namespace Coffee.Agents.CoinBox

open Baugr Coffee

def dCredit (cents : Nat) : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .coinBox, kind := .offer, body := .credit cents
    target := [.dispenser], scope := [.coinBox, .dispenser, .display] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .coinBox [dCredit 100]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

/-- Concrete black-box `LocalStep` for `CoinBox`, proving full 6-layer `FullAutonomy`! -/
def coinBoxLocalStep : LocalStep CoffeeAgent CoffeeBody CoffeeCond Nat :=
  fun cents _ nextCents δ =>
    (nextCents = cents + 100 ∧ δ = { emitted := [dCredit (cents + 100)], withdrawn := [] }) ∨
    (nextCents = cents ∧ δ = { emitted := [], withdrawn := [] })

theorem full_autonomy {E : Type} :
    FullAutonomy .coinBox (coinBoxLocalStep.toAgentStep (E := E) .coinBox) :=
  localStep_fullAutonomy .coinBox coinBoxLocalStep (by
    rintro s fs s' δ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact ⟨by simp [dCredit], (fun _ h => nomatch h)⟩
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)

end Coffee.Agents.CoinBox
";

const AGENT_DISPENSER_LEAN: &str = r"/-
  Coffee.Agents.Dispenser — Independent Modular Agent Proof
-/
import Baugr
import Coffee.Types

namespace Coffee.Agents.Dispenser

open Baugr Coffee

def dCreditAccept : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .dispenser, kind := .accept, body := .credit 0
    target := [.coinBox], scope := [.dispenser, .coinBox, .stdin, .display] }

def dEspressoOffer : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .dispenser, kind := .offer, body := .drinkOffer .espresso
    cond   := some .creditRequired
    target := [.stdin], scope := [.dispenser, .stdin, .display] }

def dVendedEspresso : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .dispenser, kind := .offer, body := .vended .espresso
    target := [.stdout], scope := [.dispenser, .stdout, .display] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .dispenser [dCreditAccept, dEspressoOffer, dVendedEspresso]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end Coffee.Agents.Dispenser
";

const AGENT_DISPLAY_LEAN: &str = r"/-
  Coffee.Agents.Display — Independent Modular Agent Proof (Passive in `scope \ target`)
-/
import Baugr
import Coffee.Types

namespace Coffee.Agents.Display

open Baugr Coffee

def dFrame : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .display, kind := .offer, body := .frame 1
    target := [.stdout], scope := [.display, .stdout] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .display [dFrame]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end Coffee.Agents.Display
";

const AGENT_STDIN_LEAN: &str = r"/-
  Coffee.Agents.Stdin — Independent Modular Input Boundary Agent Proof
-/
import Baugr
import Coffee.Types

namespace Coffee.Agents.Stdin

open Baugr Coffee

def dCoin : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .stdin, kind := .impose, body := .coin 100
    target := [.coinBox], scope := [.stdin, .coinBox] }

def dOrderEspresso : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .stdin, kind := .accept, body := .drinkOffer .espresso
    target := [.dispenser], scope := [.stdin, .dispenser, .display] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .stdin [dCoin, dOrderEspresso]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end Coffee.Agents.Stdin
";

const AGENT_STDOUT_LEAN: &str = r"/-
  Coffee.Agents.Stdout — Independent Modular Output Boundary Agent Proof
-/
import Baugr
import Coffee.Types

namespace Coffee.Agents.Stdout

open Baugr Coffee

def dAcceptFrame : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .stdout, kind := .accept, body := .frame 0
    target := [.display], scope := [.stdout, .display] }

def dAcceptVended : Directional CoffeeAgent CoffeeBody CoffeeCond :=
  { source := .stdout, kind := .accept, body := .vended .espresso
    target := [.dispenser], scope := [.stdout, .dispenser] }

def agent : Agent CoffeeAgent CoffeeBody CoffeeCond :=
  Agent.atomic .stdout [dAcceptFrame, dAcceptVended]

baugr_prove agent
baugr_prove_rel agent compat coffeeCompat satisfies coffeeSatisfies

end Coffee.Agents.Stdout
";

const COFFEE_WORLD_LEAN: &str = r"/-
  Coffee.World — Compositional Multi-Agent Proof & Trace-Capability Bridge

  Imports the 6 independently compiled per-agent `.olean` modules and lifts their proofs
  compositionally in O(1) via `baugr_prove_compose` & `baugr_prove_compose_rel`!
-/
import Baugr
import Coffee.Types
import Coffee.Agents.Restocker
import Coffee.Agents.CoinBox
import Coffee.Agents.Dispenser
import Coffee.Agents.Display
import Coffee.Agents.Stdin
import Coffee.Agents.Stdout

namespace Coffee

open Baugr

-- Pairwise binary composition reusing each agent's independently compiled `.olean` proofs!
def coreMachine     := Agent.compose Agents.CoinBox.agent    Agents.Dispenser.agent
def machineInternal := Agent.compose coreMachine             Agents.Display.agent
def stockedMachine  := Agent.compose Agents.Restocker.agent  machineInternal
def ioBoundary      := Agent.compose Agents.Stdin.agent      Agents.Stdout.agent
def coffeeWorld     := Agent.compose stockedMachine          ioBoundary

baugr_prove_compose coreMachine     from Agents.CoinBox.agent   + Agents.Dispenser.agent
baugr_prove_compose machineInternal from coreMachine            + Agents.Display.agent
baugr_prove_compose stockedMachine  from Agents.Restocker.agent + machineInternal
baugr_prove_compose ioBoundary      from Agents.Stdin.agent     + Agents.Stdout.agent
baugr_prove_compose coffeeWorld     from stockedMachine         + ioBoundary

baugr_prove_compose_rel coreMachine     from Agents.CoinBox.agent + Agents.Dispenser.agent compat coffeeCompat satisfies coffeeSatisfies
baugr_prove_compose_rel machineInternal from coreMachine          + Agents.Display.agent   compat coffeeCompat satisfies coffeeSatisfies

-- Static Trace-Capability Bridge: ANY future trace staying inside `coffeeEnvelope`
-- (even with randomized stock counts & dynamic credit/frames!) automatically inherits
-- both `TraceSelfScoped` and `TraceCooperativeScope`!
theorem coffeeEnvelope_trace_capability
    (tr : Trace CoffeeAgent CoffeeBody CoffeeCond)
    (henv : TraceWithinEnvelope coffeeEnvelope tr) :
    TraceSelfScoped tr ∧ TraceCooperativeScope tr :=
  ⟨traceWithinEnvelope_implies_selfScoped (fun _ h => h.1) henv,
   traceWithinEnvelope_implies_cooperativeScope (fun _ h => h) henv⟩

-- Observer Coarse-Graining: collapse `{CoinBox, Dispenser, Display}` into one `Machine` grain!
inductive CoarseActor where
  | restocker
  | machine
  | terminal
  deriving DecidableEq, Repr

def zoomOut : CoffeeAgent → CoarseActor
  | .restocker => .restocker
  | .coinBox   => .machine
  | .dispenser => .machine
  | .display   => .machine
  | .stdin     => .terminal
  | .stdout    => .terminal

-- Interior credit exchange (`CoinBox <-> Dispenser`) stays inside `directoryOf zoomOut coffeeWorld`!
example : Agents.CoinBox.dCredit 100 ∈ (directoryOf zoomOut coffeeWorld).interiorDirs := by decide
example : Agents.Dispenser.dEspressoOffer ∈ (directoryOf zoomOut coffeeWorld).exteriorDirs := by decide

end Coffee
";
