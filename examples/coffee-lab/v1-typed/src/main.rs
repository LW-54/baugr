//! Runnable ASCII-art CLI for `coffee-typed` (Implementation 1).

use std::env;
use std::io::{self, BufRead, Write};
use std::time::{SystemTime, UNIX_EPOCH};

use coffee_typed::machine::{Cmd, CoffeeSystem, Drink};

fn parse_cmd(line: &str) -> Option<Cmd> {
    let mut parts = line.split_whitespace();
    match parts.next()?.to_ascii_lowercase().as_str() {
        "c" | "coin" => Some(Cmd::Coin(
            parts.next().and_then(|s| s.parse().ok()).unwrap_or(100),
        )),
        "1" | "espresso" => Some(Cmd::Order(Drink::Espresso)),
        "2" | "latte" => Some(Cmd::Order(Drink::Latte)),
        "3" | "cocoa" => Some(Cmd::Order(Drink::Cocoa)),
        "r" | "restock" => Some(Cmd::Restock),
        "h" | "help" => Some(Cmd::Help),
        "q" | "quit" => Some(Cmd::Quit),
        _ => None,
    }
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

    let mut sys = CoffeeSystem::new(seed, false);
    for f in sys.settle() {
        let _ = writeln!(io::stdout(), "\n{f}");
    }

    if let Some(sc) = script {
        for raw in sc.split(';') {
            if let Some(cmd) = parse_cmd(raw) {
                sys.input(cmd);
                if cmd == Cmd::Quit {
                    break;
                }
                for f in sys.settle() {
                    let _ = writeln!(io::stdout(), "\n{f}");
                }
            }
        }
        return;
    }

    let stdin = io::stdin();
    let mut out = io::stdout();
    loop {
        let _ = write!(out, "\ncoffee-typed> ");
        let _ = out.flush();
        let mut line = String::new();
        if stdin.lock().read_line(&mut line).unwrap_or(0) == 0 {
            break;
        }
        if let Some(cmd) = parse_cmd(&line) {
            sys.input(cmd);
            if cmd == Cmd::Quit {
                break;
            }
            for f in sys.settle() {
                let _ = writeln!(out, "\n{f}");
            }
        }
    }
}
