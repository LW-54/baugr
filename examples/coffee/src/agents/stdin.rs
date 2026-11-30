//! `StdinAgent` — autonomous input boundary translating keyboard commands into directionals.

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium, UserCommand};
use crate::domain::{CoffeeAgent, CoffeeBody};

#[derive(Debug, Clone, Default)]
pub struct StdinAgent {
    commands_handled: u64,
}

#[baugr_macros::agent(
    id = CoffeeAgent::Stdin,
    module = "Stdin",
    pkg = "Coffee",
    types = (CoffeeAgent, CoffeeBody, CoffeeCond),
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
impl StdinAgent {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            commands_handled: 0,
        }
    }

    pub fn handle_command(&mut self, cmd: UserCommand, medium: &mut CoffeeMedium) {
        self.commands_handled = self.commands_handled.saturating_add(1);
        let _visible = medium.observe_fragments(&CoffeeAgent::Stdin);
        match cmd {
            UserCommand::InsertCoin(cents) => {
                medium.emit(
                    &CoffeeAgent::Stdin,
                    CoffeeDirectional {
                        source: CoffeeAgent::Stdin,
                        kind: DirKind::Impose,
                        body: CoffeeBody::Coin { cents },
                        cond: None,
                        target: vec![CoffeeAgent::CoinBox],
                        scope: vec![CoffeeAgent::Stdin, CoffeeAgent::CoinBox],
                    },
                );
            }
            UserCommand::Order(drink) => {
                medium.emit(
                    &CoffeeAgent::Stdin,
                    CoffeeDirectional {
                        source: CoffeeAgent::Stdin,
                        kind: DirKind::Accept,
                        body: CoffeeBody::DrinkOffer(drink),
                        cond: None,
                        target: vec![CoffeeAgent::Dispenser],
                        scope: vec![
                            CoffeeAgent::Stdin,
                            CoffeeAgent::Dispenser,
                            CoffeeAgent::Display,
                        ],
                    },
                );
            }
            UserCommand::Restock => {
                medium.emit(
                    &CoffeeAgent::Stdin,
                    CoffeeDirectional {
                        source: CoffeeAgent::Stdin,
                        kind: DirKind::Impose,
                        body: CoffeeBody::RestockReq,
                        cond: None,
                        target: vec![CoffeeAgent::Restocker],
                        scope: vec![CoffeeAgent::Stdin, CoffeeAgent::Restocker],
                    },
                );
            }
            UserCommand::Help | UserCommand::Quit => {
                medium.record_act(&CoffeeAgent::Stdin);
            }
        }
    }
}
