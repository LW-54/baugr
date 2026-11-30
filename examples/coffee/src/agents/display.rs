//! `Display` — passive observer strictly in `scope \ target`, renders live ASCII art.

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium};
use crate::domain::{CoffeeAgent, CoffeeBody, Drink};

#[derive(Debug, Clone, Default)]
pub struct Display {
    frame_seq: u64,
    last_rendered: String,
}

#[baugr_macros::agent(
    id = CoffeeAgent::Display,
    module = "Display",
    pkg = "Coffee",
    types = (CoffeeAgent, CoffeeBody, CoffeeCond),
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
impl Display {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            frame_seq: 0,
            last_rendered: String::new(),
        }
    }

    #[must_use]
    pub fn latest_ascii(&self) -> &str {
        &self.last_rendered
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) {
        let fragments = medium.observe_fragments(&CoffeeAgent::Display);

        let mut credit_cents: u32 = 0;
        let mut available = [false; 3];
        let mut last_vended: Option<Drink> = None;

        for d in &fragments {
            if d.kind == DirKind::Offer {
                match d.body {
                    CoffeeBody::Credit { cents } if d.source == CoffeeAgent::CoinBox => {
                        credit_cents = cents;
                    }
                    CoffeeBody::DrinkOffer(drink) if d.source == CoffeeAgent::Dispenser => {
                        if let Some(slot) = available.get_mut(drink.index()) {
                            *slot = true;
                        }
                    }
                    CoffeeBody::Vended(drink) if d.source == CoffeeAgent::Dispenser => {
                        last_vended = Some(drink);
                    }
                    _ => {}
                }
            }
        }

        let ascii = render_coffee_machine_ascii(credit_cents, available, last_vended);
        if ascii != self.last_rendered {
            self.last_rendered = ascii;
            self.frame_seq = self.frame_seq.saturating_add(1);
            medium.withdraw_where(&CoffeeAgent::Display, |d| {
                matches!(d.body, CoffeeBody::Frame { .. })
            });
            medium.emit(
                &CoffeeAgent::Display,
                CoffeeDirectional {
                    source: CoffeeAgent::Display,
                    kind: DirKind::Offer,
                    body: CoffeeBody::Frame {
                        seq: self.frame_seq,
                    },
                    cond: None,
                    target: vec![CoffeeAgent::Stdout],
                    scope: vec![CoffeeAgent::Display, CoffeeAgent::Stdout],
                },
            );
        }
    }
}

fn render_coffee_machine_ascii(
    credit_cents: u32,
    available: [bool; 3],
    last_vended: Option<Drink>,
) -> String {
    let dollars = credit_cents / 100;
    let rem_cents = credit_cents % 100;
    let status = |drink: Drink| -> &'static str {
        if available.get(drink.index()).copied().unwrap_or(false) {
            "READY   "
        } else {
            "SOLD OUT"
        }
    };
    let credit_str = format!("${dollars}.{rem_cents:02}");
    let (cup_line1, cup_line2, cup_line3, banner) = match last_vended {
        Some(drink) => (
            "      ( (     ",
            "    .------.  ",
            "    |~~~~~~|] ",
            format!("Served hot {}!", drink.name()),
        ),
        None => (
            "              ",
            "    .------.  ",
            "    |      |] ",
            "Insert coin & pick a drink.".to_string(),
        ),
    };

    format!(
        "\
+-------------------------------------------+
|       BAUGR AUTONOMOUS COFFEE BAR         |
+-------------------------------------------+
|  CREDIT: {credit_str:<32} |
|  [1] Espresso  ($1.00)  [{esp}]        |
|  [2] Latte     ($1.50)  [{lat}]        |
|  [3] Cocoa     ($1.20)  [{coc}]        |
+----------------------+--------------------+
|    ______________    |  Commands:         |
|   |  __________  |   |   c [amt]  coin    |
|   | |__________| |   |   1/2/3    order   |
|   |     ||       |   |   r        restock |
|   |{cup1}|   |   q        quit    |
|   |{cup2}|   |                    |
|   |{cup3}|   |                    |
|   |____'----'____|   |                    |
+----------------------+--------------------+
|  {banner:<40} |
+-------------------------------------------+",
        esp = status(Drink::Espresso),
        lat = status(Drink::Latte),
        coc = status(Drink::Cocoa),
        cup1 = cup_line1,
        cup2 = cup_line2,
        cup3 = cup_line3,
    )
}
