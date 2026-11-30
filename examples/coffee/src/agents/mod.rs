//! Modular per-agent implementations (one `.rs` file per autonomous Promise Theory agent).

pub mod coin_box;
pub mod dispenser;
pub mod display;
pub mod restocker;
pub mod stdin;
pub mod stdout;

use crate::adapter::{Directional, ScopedMedium};
use crate::domain::{CoffeeAgent, CoffeeBody, CoffeeCond, Drink};

pub type CoffeeDirectional = Directional<CoffeeAgent, CoffeeBody, CoffeeCond>;
pub type CoffeeMedium = ScopedMedium<CoffeeAgent, CoffeeBody, CoffeeCond>;

/// User commands decoded by the `Stdin` boundary agent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UserCommand {
    InsertCoin(u32),
    Order(Drink),
    Restock,
    Help,
    Quit,
}

pub use coin_box::CoinBox;
pub use dispenser::Dispenser;
pub use display::Display;
pub use restocker::Restocker;
pub use stdin::StdinAgent;
pub use stdout::StdoutAgent;
