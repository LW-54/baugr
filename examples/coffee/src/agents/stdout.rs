//! `StdoutAgent` — autonomous output boundary accepting `-frame` and `-vended`.

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium};
use crate::domain::{CoffeeAgent, CoffeeBody, Drink};

#[derive(Debug, Clone, Default)]
pub struct StdoutAgent {
    declared_accepts: bool,
    last_frame_seq: u64,
}

#[baugr_macros::agent(
    id = CoffeeAgent::Stdout,
    module = "Stdout",
    pkg = "Coffee",
    types = (CoffeeAgent, CoffeeBody, CoffeeCond),
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
impl StdoutAgent {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            declared_accepts: false,
            last_frame_seq: 0,
        }
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) -> bool {
        if !self.declared_accepts {
            self.declared_accepts = true;
            medium.emit(
                &CoffeeAgent::Stdout,
                CoffeeDirectional {
                    source: CoffeeAgent::Stdout,
                    kind: DirKind::Accept,
                    body: CoffeeBody::Frame { seq: 0 },
                    cond: None,
                    target: vec![CoffeeAgent::Display],
                    scope: vec![CoffeeAgent::Stdout, CoffeeAgent::Display],
                },
            );
            medium.emit(
                &CoffeeAgent::Stdout,
                CoffeeDirectional {
                    source: CoffeeAgent::Stdout,
                    kind: DirKind::Accept,
                    body: CoffeeBody::Vended(Drink::Espresso),
                    cond: None,
                    target: vec![CoffeeAgent::Dispenser],
                    scope: vec![CoffeeAgent::Stdout, CoffeeAgent::Dispenser],
                },
            );
        }

        let fragments = medium.observe_fragments(&CoffeeAgent::Stdout);
        let mut latest_seq = self.last_frame_seq;
        for d in &fragments {
            if d.kind == DirKind::Offer
                && d.source == CoffeeAgent::Display
                && d.target.contains(&CoffeeAgent::Stdout)
                && let CoffeeBody::Frame { seq } = d.body
                && seq > latest_seq
            {
                latest_seq = seq;
            }
        }

        if latest_seq > self.last_frame_seq {
            self.last_frame_seq = latest_seq;
            medium.record_act(&CoffeeAgent::Stdout);
            true
        } else {
            false
        }
    }
}
