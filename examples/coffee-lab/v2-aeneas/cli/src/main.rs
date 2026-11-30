//! Thin interactive/scripted ASCII-art shell executing `coffee-aeneas-core` (all 4 MIR-verified agents!).

use std::env;
use std::io::{self, BufRead, Write};
use std::time::{SystemTime, UNIX_EPOCH};

use coffee_aeneas_core::{
    CoinBoxState, CoinEvent, CoreDrink, DispenserState, DisplayState, RestockerState,
    coin_box_step, dispenser_restock, dispenser_vend, display_step, offers_drink, restocker_step,
};

enum Cmd {
    Coin(u32),
    Order(CoreDrink),
    Restock,
    Help,
    Quit,
}

fn parse_cmd(line: &str) -> Option<Cmd> {
    let mut parts = line.split_whitespace();
    match parts.next()?.to_ascii_lowercase().as_str() {
        "c" | "coin" => Some(Cmd::Coin(
            parts.next().and_then(|s| s.parse().ok()).unwrap_or(100),
        )),
        "1" | "espresso" => Some(Cmd::Order(CoreDrink::Espresso)),
        "2" | "latte" => Some(Cmd::Order(CoreDrink::Latte)),
        "3" | "cocoa" => Some(Cmd::Order(CoreDrink::Cocoa)),
        "r" | "restock" => Some(Cmd::Restock),
        "h" | "help" => Some(Cmd::Help),
        "q" | "quit" => Some(Cmd::Quit),
        _ => None,
    }
}

const fn drink_name(d: &CoreDrink) -> &'static str {
    match d {
        CoreDrink::Espresso => "espresso",
        CoreDrink::Latte => "latte",
        CoreDrink::Cocoa => "cocoa",
    }
}

fn render(credit: u32, disp: &DispenserState, last: Option<&CoreDrink>, seq: u64) -> String {
    let credit_str = format!("${}.{:02}  (frame #{seq})", credit / 100, credit % 100);
    let badge = |d: &CoreDrink| {
        if offers_drink(disp, d) {
            "READY   "
        } else {
            "SOLD OUT"
        }
    };
    let (s1, s2, s3, msg) = match last {
        Some(d) => (
            "      ( (     ",
            "    .------.  ",
            "    |~~~~~~|] ",
            format!("Served hot {}!", drink_name(d)),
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
|   COFFEE-AENEAS (4 MIR-Verified Agents)   |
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
        e = badge(&CoreDrink::Espresso),
        l = badge(&CoreDrink::Latte),
        c = badge(&CoreDrink::Cocoa),
    )
}

fn main() {
    let mut seed = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(42, |d| u64::try_from(d.as_nanos()).unwrap_or(42));
    let mut script = None;

    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--seed" => {
                if let Some(v) = args.next().and_then(|s| s.parse().ok()) {
                    seed = v;
                }
            }
            "--script" => script = args.next(),
            _ => {}
        }
    }

    let mut restocker = RestockerState { seed };
    let mut coin_box = CoinBoxState { cents: 0 };
    let mut dispenser = DispenserState {
        esp: 0,
        lat: 0,
        coc: 0,
    };
    let mut display = DisplayState { seq: 0 };
    let mut last_vended: Option<CoreDrink> = None;

    let batch = restocker_step(&mut restocker);
    dispenser_restock(&mut dispenser, &batch);
    let offer = coin_box_step(&mut coin_box, &CoinEvent::Noop);
    let frame = display_step(&mut display);
    let _ = writeln!(
        io::stdout(),
        "\n{}",
        render(offer.cents, &dispenser, last_vended.as_ref(), frame.seq)
    );

    let mut apply = |cmd: Cmd| -> bool {
        match cmd {
            Cmd::Quit => return true,
            Cmd::Help => {
                let _ = writeln!(
                    io::stdout(),
                    "Commands: c [cents] | 1 (espresso) | 2 (latte) | 3 (cocoa) | r (restock) | q (quit)"
                );
                return false;
            }
            Cmd::Coin(c) => {
                let _ = coin_box_step(&mut coin_box, &CoinEvent::InsertCoin(c));
            }
            Cmd::Order(drink) => {
                let out = dispenser_vend(&mut dispenser, coin_box.cents, &drink);
                if out.vended {
                    let _ = coin_box_step(&mut coin_box, &CoinEvent::Deduct(out.charged_cents));
                    last_vended = Some(drink);
                }
            }
            Cmd::Restock => {
                let b = restocker_step(&mut restocker);
                dispenser_restock(&mut dispenser, &b);
            }
        }
        let offer = coin_box_step(&mut coin_box, &CoinEvent::Noop);
        let frame = display_step(&mut display);
        let _ = writeln!(
            io::stdout(),
            "\n{}",
            render(offer.cents, &dispenser, last_vended.as_ref(), frame.seq)
        );
        false
    };

    if let Some(sc) = script {
        for raw in sc.split(';') {
            if let Some(cmd) = parse_cmd(raw)
                && apply(cmd)
            {
                break;
            }
        }
        return;
    }

    let stdin = io::stdin();
    let mut out = io::stdout();
    loop {
        let _ = write!(out, "\ncoffee-aeneas> ");
        let _ = out.flush();
        let mut line = String::new();
        if stdin.lock().read_line(&mut line).unwrap_or(0) == 0 {
            break;
        }
        if let Some(cmd) = parse_cmd(&line)
            && apply(cmd)
        {
            break;
        }
    }
}
