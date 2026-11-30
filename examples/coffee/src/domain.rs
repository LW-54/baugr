//! Domain types for the Promise Theory Coffee Machine.
//!
//! Annotated with `#[baugr_macros::domain]` so their Lean 4 `inductive` definitions are
//! extracted directly from this Rust AST under `--features baugr-proof` (0 bytes in production!).

#[cfg(feature = "trace")]
use crate::adapter::ToLeanExpr;

/// Every component — including terminal I/O — is an autonomous Promise Theory agent.
#[baugr_macros::domain]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoffeeAgent {
    Restocker,
    CoinBox,
    Dispenser,
    Display,
    Stdin,
    Stdout,
}

#[cfg(feature = "trace")]
impl ToLeanExpr for CoffeeAgent {
    fn to_lean_expr(&self) -> String {
        match self {
            Self::Restocker => ".restocker",
            Self::CoinBox => ".coinBox",
            Self::Dispenser => ".dispenser",
            Self::Display => ".display",
            Self::Stdin => ".stdin",
            Self::Stdout => ".stdout",
        }
        .to_string()
    }
}

/// Available drinks in the coffee machine.
#[baugr_macros::domain]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Drink {
    Espresso,
    Latte,
    Cocoa,
}

impl Drink {
    pub const ALL: [Self; 3] = [Self::Espresso, Self::Latte, Self::Cocoa];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Espresso => "espresso",
            Self::Latte => "latte",
            Self::Cocoa => "cocoa",
        }
    }

    #[must_use]
    pub const fn price_cents(self) -> u32 {
        match self {
            Self::Espresso => 100,
            Self::Latte => 150,
            Self::Cocoa => 120,
        }
    }

    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            Self::Espresso => 0,
            Self::Latte => 1,
            Self::Cocoa => 2,
        }
    }
}

#[cfg(feature = "trace")]
impl ToLeanExpr for Drink {
    fn to_lean_expr(&self) -> String {
        match self {
            Self::Espresso => ".espresso",
            Self::Latte => ".latte",
            Self::Cocoa => ".cocoa",
        }
        .to_string()
    }
}

/// Promise/imposition bodies exchanged over the scoped medium.
#[baugr_macros::domain]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoffeeBody {
    /// Restocker imposes stock replenishment for a drink.
    Stock { drink: Drink, qty: u8 },
    /// `Stdin` imposes a coin insertion onto `CoinBox`.
    Coin { cents: u32 },
    /// `CoinBox` offers current credit; `Dispenser` accepts credit.
    Credit { cents: u32 },
    /// Dispenser imposes credit deduction after vending a drink.
    Deduct { cents: u32 },
    /// Dispenser offers a drink (conditional on `CreditRequired`); Stdin accepts a drink.
    DrinkOffer(Drink),
    /// Dispenser offers a vended drink notification to Stdout/Display.
    Vended(Drink),
    /// Stdin imposes a restock request onto Restocker.
    RestockReq,
    /// Display offers a rendered ASCII-art frame to Stdout.
    Frame { seq: u64 },
}

#[cfg(feature = "trace")]
impl ToLeanExpr for CoffeeBody {
    fn to_lean_expr(&self) -> String {
        match self {
            Self::Stock { drink, qty } => format!(".stock {} {}", drink.to_lean_expr(), qty),
            Self::Coin { cents } => format!(".coin {cents}"),
            Self::Credit { cents } => format!(".credit {cents}"),
            Self::Deduct { cents } => format!(".deduct {cents}"),
            Self::DrinkOffer(drink) => format!(".drinkOffer {}", drink.to_lean_expr()),
            Self::Vended(drink) => format!(".vended {}", drink.to_lean_expr()),
            Self::RestockReq => ".restockReq".to_string(),
            Self::Frame { seq } => format!(".frame {seq}"),
        }
    }
}

/// Prerequisite condition type (`C`) for conditional promises (`+drink | creditRequired`).
#[baugr_macros::domain]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoffeeCond {
    CreditRequired,
}

#[cfg(feature = "trace")]
impl ToLeanExpr for CoffeeCond {
    fn to_lean_expr(&self) -> String {
        match self {
            Self::CreditRequired => ".creditRequired".to_string(),
        }
    }
}

/// Assembles `Coffee/Types.lean` from the proc-macro-extracted `BAUGR_LEAN_DECL` constants
/// plus observer-local `coffeeCompat`, `coffeeSatisfies`, and dynamic `coffeeEnvelope`.
#[cfg(feature = "baugr-proof")]
#[must_use]
pub fn build_types_lean() -> String {
    format!(
        "\
/-
  Coffee.Types — Extracted Directly From `src/domain.rs` via `#[baugr_macros::domain]`
-/
import Baugr

namespace Coffee

open Baugr

{}
{}
{}
{}
def coffeeCompat : CoffeeBody → CoffeeBody → Prop
  | .credit _,      .credit _      => True
  | .drinkOffer d₁, .drinkOffer d₂ => d₁ = d₂
  | .vended _,      .vended _      => True
  | .frame _,       .frame _       => True
  | _,              _              => False

instance (b₁ b₂ : CoffeeBody) : Decidable (coffeeCompat b₁ b₂) := by
  unfold coffeeCompat
  cases b₁ <;> cases b₂ <;> infer_instance

def coffeeSatisfies : CoffeeBody → CoffeeCond → Prop
  | .credit _, .creditRequired => True
  | _,         _               => False

instance (b : CoffeeBody) (c : CoffeeCond) : Decidable (coffeeSatisfies b c) := by
  unfold coffeeSatisfies
  cases b <;> cases c <;> infer_instance

def coffeeEnvelope (d : Directional CoffeeAgent CoffeeBody CoffeeCond) : Prop :=
  d.CooperativeScope

instance (d : Directional CoffeeAgent CoffeeBody CoffeeCond) : Decidable (coffeeEnvelope d) :=
  inferInstanceAs (Decidable d.CooperativeScope)

theorem coffeeEnvelope_trace_capability
    (tr : Trace CoffeeAgent CoffeeBody CoffeeCond)
    (henv : TraceWithinEnvelope coffeeEnvelope tr) :
    TraceSelfScoped tr ∧ TraceCooperativeScope tr :=
  ⟨traceWithinEnvelope_implies_selfScoped (fun _ h => h.1) henv,
   traceWithinEnvelope_implies_cooperativeScope (fun _ h => h) henv⟩

end Coffee
",
        CoffeeAgent::BAUGR_LEAN_DECL,
        Drink::BAUGR_LEAN_DECL,
        CoffeeBody::BAUGR_LEAN_DECL,
        CoffeeCond::BAUGR_LEAN_DECL,
    )
}
