//! Domain types for the Promise Theory Coffee Machine (`CoffeeAgent`, `Drink`, `CoffeeBody`).

use crate::adapter::ToLeanExpr;

/// Every component — including terminal I/O — is an autonomous Promise Theory agent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoffeeAgent {
    Restocker,
    CoinBox,
    Dispenser,
    Display,
    Stdin,
    Stdout,
}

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
    /// Dispenser offers a drink (conditional on `Credit`); Stdin accepts a drink.
    DrinkOffer(Drink),
    /// Dispenser offers a vended drink notification to Stdout/Display.
    Vended(Drink),
    /// Stdin imposes a restock request onto Restocker.
    RestockReq,
    /// Display offers a rendered ASCII-art frame to Stdout.
    Frame { seq: u64 },
}

impl ToLeanExpr for CoffeeBody {
    fn to_lean_expr(&self) -> String {
        match self {
            Self::Stock { drink, qty } => {
                format!(".stock {} {}", drink.to_lean_expr(), qty)
            }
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
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoffeeCond {
    CreditRequired,
}

impl ToLeanExpr for CoffeeCond {
    fn to_lean_expr(&self) -> String {
        match self {
            Self::CreditRequired => ".creditRequired".to_string(),
        }
    }
}
