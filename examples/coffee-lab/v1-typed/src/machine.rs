//! All 6 autonomous coffee machine agents in ONE clean, idiomatic Rust file.
//!
//! Notice how concise and ergonomic capability-typed `Port<Role>` makes every agent:
//!   - No forced 1-file-per-agent layout in Rust (all 6 live cleanly here!).
//!   - Every agent STILL emits its own independent, composable `.lean` proof via `AgentEnvelope`.
//!   - Single source of truth: runtime `Port` emissions and `AgentEnvelope` share the exact same
//!     `cooperative_dir` constructors!

use crate::port::{AgentRole, DirKind, Directional, LeanRepr, Medium, Port, cooperative_dir};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoffeeAgent {
    Restocker,
    CoinBox,
    Dispenser,
    Display,
    Stdin,
    Stdout,
}

impl LeanRepr for CoffeeAgent {
    fn to_lean(&self) -> String {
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
    pub const fn price(self) -> u32 {
        match self {
            Self::Espresso => 100,
            Self::Latte => 150,
            Self::Cocoa => 120,
        }
    }

    #[must_use]
    pub const fn idx(self) -> usize {
        match self {
            Self::Espresso => 0,
            Self::Latte => 1,
            Self::Cocoa => 2,
        }
    }
}

impl LeanRepr for Drink {
    fn to_lean(&self) -> String {
        match self {
            Self::Espresso => ".espresso",
            Self::Latte => ".latte",
            Self::Cocoa => ".cocoa",
        }
        .to_string()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoffeeBody {
    Stock { drink: Drink, qty: u8 },
    Coin(u32),
    Credit(u32),
    Deduct(u32),
    DrinkOffer(Drink),
    Vended(Drink),
    RestockReq,
    Frame(u64),
}

impl LeanRepr for CoffeeBody {
    fn to_lean(&self) -> String {
        match self {
            Self::Stock { drink, qty } => format!(".stock {} {qty}", drink.to_lean()),
            Self::Coin(c) => format!(".coin {c}"),
            Self::Credit(c) => format!(".credit {c}"),
            Self::Deduct(c) => format!(".deduct {c}"),
            Self::DrinkOffer(d) => format!(".drinkOffer {}", d.to_lean()),
            Self::Vended(d) => format!(".vended {}", d.to_lean()),
            Self::RestockReq => ".restockReq".to_string(),
            Self::Frame(s) => format!(".frame {s}"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoffeeCond {
    CreditRequired,
}

impl LeanRepr for CoffeeCond {
    fn to_lean(&self) -> String {
        match self {
            Self::CreditRequired => ".creditRequired".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cmd {
    Coin(u32),
    Order(Drink),
    Restock,
    Help,
    Quit,
}

pub type CoffeeDir = Directional<CoffeeAgent, CoffeeBody, CoffeeCond>;
pub type CoffeeMedium = Medium<CoffeeAgent, CoffeeBody, CoffeeCond>;

/// Static role markers — zero runtime size, compile-time A1/A2 enforcement!
pub struct RestockerRole;
pub struct CoinBoxRole;
pub struct DispenserRole;
pub struct DisplayRole;
pub struct StdinRole;
pub struct StdoutRole;

impl AgentRole<CoffeeAgent> for RestockerRole {
    const ID: CoffeeAgent = CoffeeAgent::Restocker;
    const LEAN_MODULE: &'static str = "Restocker";
}
impl AgentRole<CoffeeAgent> for CoinBoxRole {
    const ID: CoffeeAgent = CoffeeAgent::CoinBox;
    const LEAN_MODULE: &'static str = "CoinBox";
}
impl AgentRole<CoffeeAgent> for DispenserRole {
    const ID: CoffeeAgent = CoffeeAgent::Dispenser;
    const LEAN_MODULE: &'static str = "Dispenser";
}
impl AgentRole<CoffeeAgent> for DisplayRole {
    const ID: CoffeeAgent = CoffeeAgent::Display;
    const LEAN_MODULE: &'static str = "Display";
}
impl AgentRole<CoffeeAgent> for StdinRole {
    const ID: CoffeeAgent = CoffeeAgent::Stdin;
    const LEAN_MODULE: &'static str = "Stdin";
}
impl AgentRole<CoffeeAgent> for StdoutRole {
    const ID: CoffeeAgent = CoffeeAgent::Stdout;
    const LEAN_MODULE: &'static str = "Stdout";
}

/// Shared single-source-of-truth envelope specification for each agent!
pub trait AgentEnvelope: AgentRole<CoffeeAgent> {
    fn envelope() -> Vec<CoffeeDir>;
}

impl AgentEnvelope for RestockerRole {
    fn envelope() -> Vec<CoffeeDir> {
        Drink::ALL
            .iter()
            .map(|&drink| {
                cooperative_dir(
                    Self::ID,
                    DirKind::Impose,
                    CoffeeBody::Stock { drink, qty: 2 },
                    None,
                    &[CoffeeAgent::Dispenser],
                    &[],
                )
            })
            .collect()
    }
}

impl AgentEnvelope for CoinBoxRole {
    fn envelope() -> Vec<CoffeeDir> {
        vec![cooperative_dir(
            Self::ID,
            DirKind::Offer,
            CoffeeBody::Credit(0),
            None,
            &[CoffeeAgent::Dispenser],
            &[CoffeeAgent::Display],
        )]
    }
}

impl AgentEnvelope for DispenserRole {
    fn envelope() -> Vec<CoffeeDir> {
        let mut out = vec![
            cooperative_dir(
                Self::ID,
                DirKind::Accept,
                CoffeeBody::Credit(0),
                None,
                &[CoffeeAgent::CoinBox],
                &[CoffeeAgent::Stdin, CoffeeAgent::Display],
            ),
            cooperative_dir(
                Self::ID,
                DirKind::Impose,
                CoffeeBody::Deduct(100),
                None,
                &[CoffeeAgent::CoinBox],
                &[],
            ),
        ];
        for drink in Drink::ALL {
            out.push(cooperative_dir(
                Self::ID,
                DirKind::Offer,
                CoffeeBody::DrinkOffer(drink),
                Some(CoffeeCond::CreditRequired),
                &[CoffeeAgent::Stdin],
                &[CoffeeAgent::Display],
            ));
            out.push(cooperative_dir(
                Self::ID,
                DirKind::Offer,
                CoffeeBody::Vended(drink),
                None,
                &[CoffeeAgent::Stdout],
                &[CoffeeAgent::Display],
            ));
        }
        out
    }
}

impl AgentEnvelope for DisplayRole {
    fn envelope() -> Vec<CoffeeDir> {
        vec![cooperative_dir(
            Self::ID,
            DirKind::Offer,
            CoffeeBody::Frame(1),
            None,
            &[CoffeeAgent::Stdout],
            &[],
        )]
    }
}

impl AgentEnvelope for StdinRole {
    fn envelope() -> Vec<CoffeeDir> {
        let mut out = vec![
            cooperative_dir(
                Self::ID,
                DirKind::Impose,
                CoffeeBody::Coin(100),
                None,
                &[CoffeeAgent::CoinBox],
                &[],
            ),
            cooperative_dir(
                Self::ID,
                DirKind::Impose,
                CoffeeBody::RestockReq,
                None,
                &[CoffeeAgent::Restocker],
                &[],
            ),
        ];
        for drink in Drink::ALL {
            out.push(cooperative_dir(
                Self::ID,
                DirKind::Accept,
                CoffeeBody::DrinkOffer(drink),
                None,
                &[CoffeeAgent::Dispenser],
                &[CoffeeAgent::Display],
            ));
        }
        out
    }
}

impl AgentEnvelope for StdoutRole {
    fn envelope() -> Vec<CoffeeDir> {
        let mut out = vec![cooperative_dir(
            Self::ID,
            DirKind::Accept,
            CoffeeBody::Frame(0),
            None,
            &[CoffeeAgent::Display],
            &[],
        )];
        for drink in Drink::ALL {
            out.push(cooperative_dir(
                Self::ID,
                DirKind::Accept,
                CoffeeBody::Vended(drink),
                None,
                &[CoffeeAgent::Dispenser],
                &[],
            ));
        }
        out
    }
}

// ============================================================================
// The 6 Ultra-Clean Autonomous Agent Implementations (Zero Boilerplate!)
// ============================================================================

#[derive(Debug, Clone)]
pub struct Restocker {
    rng: u64,
    initialized: bool,
    seen_reqs: usize,
}

impl Restocker {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            rng: if seed == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                seed
            },
            initialized: false,
            seen_reqs: 0,
        }
    }

    fn next_qty(&mut self) -> u8 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        match self.rng % 3 {
            0 => 1,
            1 => 2,
            _ => 3,
        }
    }

    fn restock(&mut self, port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, RestockerRole>) {
        port.withdraw_where(|d| matches!(d.body, CoffeeBody::Stock { .. }));
        for drink in Drink::ALL {
            let qty = self.next_qty();
            port.impose(
                CoffeeBody::Stock { drink, qty },
                &[CoffeeAgent::Dispenser],
                &[],
            );
        }
    }

    pub fn tick(
        &mut self,
        port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, RestockerRole>,
    ) {
        if !self.initialized {
            self.initialized = true;
            self.restock(port);
            return;
        }
        let reqs = port
            .observe()
            .iter()
            .filter(|d| {
                d.kind == DirKind::Impose
                    && d.target.contains(&CoffeeAgent::Restocker)
                    && matches!(d.body, CoffeeBody::RestockReq)
            })
            .count();
        if reqs > self.seen_reqs {
            self.seen_reqs = reqs;
            port.act();
            self.restock(port);
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct CoinBox {
    cents: u32,
    published: Option<u32>,
    seen_coins: usize,
    seen_deducts: usize,
}

impl CoinBox {
    #[must_use]
    pub const fn cents(&self) -> u32 {
        self.cents
    }

    pub fn tick(&mut self, port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, CoinBoxRole>) {
        let frags = port.observe();
        let coins: Vec<u32> = frags
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Coin(c)
                    if d.kind == DirKind::Impose && d.target.contains(&CoffeeAgent::CoinBox) =>
                {
                    Some(c)
                }
                _ => None,
            })
            .collect();
        if coins.len() > self.seen_coins {
            for &c in coins.iter().skip(self.seen_coins) {
                self.cents = self.cents.saturating_add(c);
            }
            self.seen_coins = coins.len();
            port.act();
        }

        let deducts: Vec<u32> = frags
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Deduct(c)
                    if d.kind == DirKind::Impose && d.target.contains(&CoffeeAgent::CoinBox) =>
                {
                    Some(c)
                }
                _ => None,
            })
            .collect();
        if deducts.len() > self.seen_deducts {
            for &c in deducts.iter().skip(self.seen_deducts) {
                self.cents = self.cents.saturating_sub(c);
            }
            self.seen_deducts = deducts.len();
            port.act();
        }

        if self.published != Some(self.cents) {
            port.withdraw_where(|d| matches!(d.body, CoffeeBody::Credit(_)));
            port.offer(
                CoffeeBody::Credit(self.cents),
                None,
                &[CoffeeAgent::Dispenser],
                &[CoffeeAgent::Display],
            );
            self.published = Some(self.cents);
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct Dispenser {
    stock: [u8; 3],
    declared_accept: bool,
    offered: [bool; 3],
    last_stocks: Vec<(Drink, u8)>,
    seen_orders: usize,
}

impl Dispenser {
    #[must_use]
    pub fn stock_of(&self, drink: Drink) -> u8 {
        self.stock.get(drink.idx()).copied().unwrap_or(0)
    }

    fn set_stock(&mut self, drink: Drink, v: u8) {
        if let Some(slot) = self.stock.get_mut(drink.idx()) {
            *slot = v;
        }
    }

    pub fn tick(
        &mut self,
        port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, DispenserRole>,
    ) {
        if !self.declared_accept {
            self.declared_accept = true;
            port.accept(
                CoffeeBody::Credit(0),
                &[CoffeeAgent::CoinBox],
                &[CoffeeAgent::Stdin, CoffeeAgent::Display],
            );
        }

        let frags = port.observe();
        let stocks: Vec<(Drink, u8)> = frags
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Stock { drink, qty }
                    if d.kind == DirKind::Impose && d.target.contains(&CoffeeAgent::Dispenser) =>
                {
                    Some((drink, qty))
                }
                _ => None,
            })
            .collect();
        if stocks != self.last_stocks && !stocks.is_empty() {
            for &(drink, qty) in &stocks {
                self.set_stock(drink, self.stock_of(drink).saturating_add(qty));
            }
            self.last_stocks = stocks;
            port.act();
        }

        let mut credit = frags
            .iter()
            .rev()
            .find_map(|d| match d.body {
                CoffeeBody::Credit(c)
                    if d.kind == DirKind::Offer
                        && d.source == CoffeeAgent::CoinBox
                        && d.target.contains(&CoffeeAgent::Dispenser) =>
                {
                    Some(c)
                }
                _ => None,
            })
            .unwrap_or(0);

        let orders: Vec<Drink> = frags
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::DrinkOffer(drink)
                    if d.kind == DirKind::Accept && d.target.contains(&CoffeeAgent::Dispenser) =>
                {
                    Some(drink)
                }
                _ => None,
            })
            .collect();
        if orders.len() > self.seen_orders {
            for &drink in orders.iter().skip(self.seen_orders) {
                let s = self.stock_of(drink);
                if s > 0 && credit >= drink.price() {
                    self.set_stock(drink, s.saturating_sub(1));
                    credit = credit.saturating_sub(drink.price());
                    port.act();
                    port.impose(
                        CoffeeBody::Deduct(drink.price()),
                        &[CoffeeAgent::CoinBox],
                        &[],
                    );
                    port.offer(
                        CoffeeBody::Vended(drink),
                        None,
                        &[CoffeeAgent::Stdout],
                        &[CoffeeAgent::Display],
                    );
                }
            }
            self.seen_orders = orders.len();
        }

        for drink in Drink::ALL {
            let in_stock = self.stock_of(drink) > 0;
            let was = self.offered.get(drink.idx()).copied().unwrap_or(false);
            if in_stock && !was {
                port.offer(
                    CoffeeBody::DrinkOffer(drink),
                    Some(CoffeeCond::CreditRequired),
                    &[CoffeeAgent::Stdin],
                    &[CoffeeAgent::Display],
                );
                if let Some(slot) = self.offered.get_mut(drink.idx()) {
                    *slot = true;
                }
            } else if !in_stock && was {
                port.withdraw_where(|d| d.body == CoffeeBody::DrinkOffer(drink));
                if let Some(slot) = self.offered.get_mut(drink.idx()) {
                    *slot = false;
                }
            }
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct Display {
    seq: u64,
    frame: String,
}

impl Display {
    #[must_use]
    pub fn frame(&self) -> &str {
        &self.frame
    }

    pub fn tick(&mut self, port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, DisplayRole>) {
        let frags = port.observe();
        let mut credit = 0_u32;
        let mut ready = [false; 3];
        let mut last_vended = None;
        for d in &frags {
            if d.kind == DirKind::Offer {
                match d.body {
                    CoffeeBody::Credit(c) if d.source == CoffeeAgent::CoinBox => credit = c,
                    CoffeeBody::DrinkOffer(drink) if d.source == CoffeeAgent::Dispenser => {
                        if let Some(slot) = ready.get_mut(drink.idx()) {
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
        let next = render_ascii(credit, ready, last_vended);
        if next != self.frame {
            self.frame = next;
            self.seq = self.seq.saturating_add(1);
            port.withdraw_where(|d| matches!(d.body, CoffeeBody::Frame(_)));
            port.offer(
                CoffeeBody::Frame(self.seq),
                None,
                &[CoffeeAgent::Stdout],
                &[],
            );
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct StdinAgent;

impl StdinAgent {
    pub fn handle(cmd: Cmd, port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, StdinRole>) {
        let _ = port.observe();
        match cmd {
            Cmd::Coin(c) => port.impose(CoffeeBody::Coin(c), &[CoffeeAgent::CoinBox], &[]),
            Cmd::Order(d) => port.accept(
                CoffeeBody::DrinkOffer(d),
                &[CoffeeAgent::Dispenser],
                &[CoffeeAgent::Display],
            ),
            Cmd::Restock => port.impose(CoffeeBody::RestockReq, &[CoffeeAgent::Restocker], &[]),
            Cmd::Help | Cmd::Quit => port.act(),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct StdoutAgent {
    declared: bool,
    last_seq: u64,
}

impl StdoutAgent {
    pub fn tick(
        &mut self,
        port: &mut Port<'_, CoffeeAgent, CoffeeBody, CoffeeCond, StdoutRole>,
    ) -> bool {
        if !self.declared {
            self.declared = true;
            port.accept(CoffeeBody::Frame(0), &[CoffeeAgent::Display], &[]);
            for drink in Drink::ALL {
                port.accept(CoffeeBody::Vended(drink), &[CoffeeAgent::Dispenser], &[]);
            }
        }
        let latest = port
            .observe()
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Frame(s)
                    if d.kind == DirKind::Offer
                        && d.source == CoffeeAgent::Display
                        && d.target.contains(&CoffeeAgent::Stdout) =>
                {
                    Some(s)
                }
                _ => None,
            })
            .max()
            .unwrap_or(self.last_seq);
        if latest > self.last_seq {
            self.last_seq = latest;
            port.act();
            true
        } else {
            false
        }
    }
}

/// Complete coffee world wiring all 6 autonomous agents over one `CoffeeMedium`.
#[derive(Debug, Clone)]
pub struct CoffeeSystem {
    pub medium: CoffeeMedium,
    pub restocker: Restocker,
    pub coin_box: CoinBox,
    pub dispenser: Dispenser,
    pub display: Display,
    pub stdout: StdoutAgent,
}

impl CoffeeSystem {
    #[must_use]
    pub fn new(seed: u64, record_trace: bool) -> Self {
        Self {
            medium: Medium::new(record_trace),
            restocker: Restocker::new(seed),
            coin_box: CoinBox::default(),
            dispenser: Dispenser::default(),
            display: Display::default(),
            stdout: StdoutAgent::default(),
        }
    }

    pub fn input(&mut self, cmd: Cmd) {
        StdinAgent::handle(cmd, &mut self.medium.port::<StdinRole>());
    }

    pub fn settle(&mut self) -> Vec<String> {
        let mut frames = Vec::new();
        for _ in 0..3 {
            self.restocker
                .tick(&mut self.medium.port::<RestockerRole>());
            self.coin_box.tick(&mut self.medium.port::<CoinBoxRole>());
            self.dispenser
                .tick(&mut self.medium.port::<DispenserRole>());
            self.display.tick(&mut self.medium.port::<DisplayRole>());
            if self.stdout.tick(&mut self.medium.port::<StdoutRole>()) {
                frames.push(self.display.frame().to_string());
            }
        }
        frames
    }
}

fn render_ascii(credit: u32, ready: [bool; 3], vended: Option<Drink>) -> String {
    let credit_str = format!("${}.{:02}", credit / 100, credit % 100);
    let badge = |d: Drink| {
        if ready.get(d.idx()).copied().unwrap_or(false) {
            "READY   "
        } else {
            "SOLD OUT"
        }
    };
    let (s1, s2, s3, msg) = match vended {
        Some(d) => (
            "      ( (     ",
            "    .------.  ",
            "    |~~~~~~|] ",
            format!("Served hot {}!", d.name()),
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
|   COFFEE-TYPED (Capability-Safe Rust)     |
+-------------------------------------------+
|  CREDIT: {credit_str:<32} |
|  [1] Espresso  ($1.00)  [{e}]        |
|  [2] Latte     ($1.50)  [{l}]        |
|  [3] Cocoa     ($1.20)  [{c}]        |
+----------------------+--------------------+
|    ______________    |  Commands:         |
|   |  __________  |   |   c [amt]  coin    |
|   | |__________| |   |   1/2/3    order   |
|   |     ||       |   |   r        restock |
|   |{s1}|   |   q        quit    |
|   |{s2}|   |                    |
|   |{s3}|   |                    |
|   |____'----'____|   |                    |
+----------------------+--------------------+
|  {msg:<40} |
+-------------------------------------------+",
        e = badge(Drink::Espresso),
        l = badge(Drink::Latte),
        c = badge(Drink::Cocoa),
    )
}
