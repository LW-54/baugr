//! Optional compositional superagent wrappers (`#[baugr_macros::superagent]`).
//!
//! Each superagent emits strictly 1 `.lean` file under `--features baugr-proof`
//! (0 bytes in production builds) importing its constituent agent `.lean` files
//! — completely agnostic to whether each child was proved by Option D (proc-macro)
//! or Option E (Aeneas)!

/// Internal machine superagent composing `CoinBox + Dispenser + Display`.
#[baugr_macros::superagent(
    module = "CoffeeMachine",
    pkg = "Coffee",
    members = [CoinBox, Dispenser, Display],
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
#[derive(Debug, Clone, Copy)]
pub struct CoffeeMachine;

/// Full coffee world superagent composing `Restocker + CoffeeMachine + Stdin + Stdout`.
/// Demonstrates fractal superagent nesting: `CoffeeMachine` is itself a composed superagent!
#[baugr_macros::superagent(
    module = "CoffeeWorld",
    pkg = "Coffee",
    members = [Restocker, CoffeeMachine, Stdin, Stdout],
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
#[derive(Debug, Clone, Copy)]
pub struct CoffeeWorld;
