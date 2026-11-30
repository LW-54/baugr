//! Interactive Promise Theory Coffee Machine CLI (`coffee`).
//!
//! Usage:
//!   coffee                                  # interactive ASCII-art CLI
//!   coffee --seed 42 --script "c 100; 1; q" # scripted session
//!   coffee --emit-proofs <dir>              # emit modular per-agent + composed Lean 4 package
//!   coffee --trace-out <run.lean>           # emit independent post-run Lean 4 trace proof

mod adapter;
mod agents;
mod domain;
mod lean_emit;

use std::env;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use agents::{
    CoffeeMedium, CoinBox, Dispenser, Display, Restocker, StdinAgent, StdoutAgent, UserCommand,
};
use domain::Drink;

struct CliConfig {
    seed: u64,
    script: Option<String>,
    emit_proofs: Option<PathBuf>,
    baugr_lean: PathBuf,
    trace_out: Option<PathBuf>,
    trace_name: String,
}

fn default_seed() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(42, |d| u64::try_from(d.as_nanos()).unwrap_or(42))
}

fn parse_args() -> Result<CliConfig, String> {
    let mut seed = default_seed();
    let mut script = None;
    let mut emit_proofs = None;
    let mut baugr_lean = PathBuf::from("../../lean");
    let mut trace_out = None;
    let mut trace_name = "Run001".to_string();

    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--seed" => {
                let val = args.next().ok_or("--seed requires an integer")?;
                seed = val
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --seed value: {val}"))?;
            }
            "--script" => {
                script = Some(args.next().ok_or("--script requires a command string")?);
            }
            "--emit-proofs" => {
                let dir = args.next().ok_or("--emit-proofs requires a directory")?;
                emit_proofs = Some(PathBuf::from(dir));
            }
            "--baugr-lean" => {
                let dir = args.next().ok_or("--baugr-lean requires a path")?;
                baugr_lean = PathBuf::from(dir);
            }
            "--trace-out" => {
                let file = args.next().ok_or("--trace-out requires a .lean path")?;
                trace_out = Some(PathBuf::from(file));
            }
            "--trace-name" => {
                trace_name = args
                    .next()
                    .ok_or("--trace-name requires a Lean identifier")?;
            }
            "-h" | "--help" => {
                return Err(
                    "Usage: coffee [--seed N] [--script \"c 100; 1; q\"] [--emit-proofs DIR] [--baugr-lean DIR] [--trace-out FILE.lean] [--trace-name NAME]".to_string(),
                );
            }
            other => return Err(format!("unknown argument: {other}")),
        }
    }

    Ok(CliConfig {
        seed,
        script,
        emit_proofs,
        baugr_lean,
        trace_out,
        trace_name,
    })
}

fn parse_command(line: &str) -> Option<UserCommand> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut parts = trimmed.split_whitespace();
    let head = parts.next()?.to_ascii_lowercase();
    match head.as_str() {
        "c" | "coin" => {
            let amt = parts
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .unwrap_or(100);
            Some(UserCommand::InsertCoin(amt))
        }
        "1" | "espresso" => Some(UserCommand::Order(Drink::Espresso)),
        "2" | "latte" => Some(UserCommand::Order(Drink::Latte)),
        "3" | "cocoa" => Some(UserCommand::Order(Drink::Cocoa)),
        "r" | "restock" => Some(UserCommand::Restock),
        "h" | "help" => Some(UserCommand::Help),
        "q" | "quit" | "exit" => Some(UserCommand::Quit),
        _ => None,
    }
}

struct MachineWorld {
    medium: CoffeeMedium,
    restocker: Restocker,
    coin_box: CoinBox,
    dispenser: Dispenser,
    display: Display,
    stdin_agent: StdinAgent,
    stdout_agent: StdoutAgent,
}

impl MachineWorld {
    fn new(seed: u64, record_trace: bool) -> Self {
        Self {
            medium: CoffeeMedium::new(record_trace),
            restocker: Restocker::new(seed),
            coin_box: CoinBox::new(),
            dispenser: Dispenser::new(),
            display: Display::new(),
            stdin_agent: StdinAgent::new(),
            stdout_agent: StdoutAgent::new(),
        }
    }

    /// Runs autonomous agent ticks until the display/output converges and renders if updated.
    fn settle_and_render(&mut self) -> io::Result<()> {
        for _ in 0..3 {
            self.restocker.tick(&mut self.medium);
            self.coin_box.tick(&mut self.medium);
            self.dispenser.tick(&mut self.medium);
            self.display.tick(&mut self.medium);
            if self.stdout_agent.tick(&mut self.medium) {
                let mut out = io::stdout().lock();
                writeln!(out, "\n{}", self.display.latest_ascii())?;
                out.flush()?;
            }
        }
        Ok(())
    }
}

fn run_session(cfg: &CliConfig) -> io::Result<()> {
    let record_trace = cfg.trace_out.is_some();
    let mut world = MachineWorld::new(cfg.seed, record_trace);
    world.settle_and_render()?;

    if let Some(script) = &cfg.script {
        for raw in script.split(';') {
            if let Some(cmd) = parse_command(raw) {
                world.stdin_agent.handle_command(cmd, &mut world.medium);
                if cmd == UserCommand::Quit {
                    break;
                }
                world.settle_and_render()?;
            }
        }
    } else {
        let stdin = io::stdin();
        let mut out = io::stdout();
        loop {
            write!(out, "\ncoffee> ")?;
            out.flush()?;
            let mut line = String::new();
            let n = stdin.lock().read_line(&mut line)?;
            if n == 0 {
                break;
            }
            match parse_command(&line) {
                Some(UserCommand::Quit) => {
                    world
                        .stdin_agent
                        .handle_command(UserCommand::Quit, &mut world.medium);
                    break;
                }
                Some(UserCommand::Help) => {
                    writeln!(
                        out,
                        "Commands: c [cents] | 1 (espresso) | 2 (latte) | 3 (cocoa) | r (restock) | q (quit)"
                    )?;
                }
                Some(cmd) => {
                    world.stdin_agent.handle_command(cmd, &mut world.medium);
                    world.settle_and_render()?;
                }
                None => {
                    writeln!(out, "Unknown command. Try: c 100, 1, 2, 3, r, h, q")?;
                }
            }
        }
    }

    if let Some(trace_path) = &cfg.trace_out {
        lean_emit::emit_independent_trace_file(trace_path, &cfg.trace_name, world.medium.trace())?;
        let mut out = io::stdout().lock();
        writeln!(
            out,
            "\nWrote independent Lean 4 trace proof ({} events) -> {}",
            world.medium.trace().len(),
            trace_path.display()
        )?;
    }

    Ok(())
}

fn main() {
    let cfg = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            return;
        }
    };

    if let Some(proofs_dir) = &cfg.emit_proofs {
        let baugr_abs = fs_canonicalize_or_keep(&cfg.baugr_lean);
        if let Err(err) = lean_emit::emit_modular_proof_project(proofs_dir, &baugr_abs) {
            let _ = writeln!(io::stderr(), "failed to emit proofs: {err}");
            return;
        }
        let _ = writeln!(
            io::stdout(),
            "Emitted modular Lean 4 agent & world proofs -> {}",
            proofs_dir.display()
        );
        // If only `--emit-proofs` was passed without `--script` or `--trace-out`, stop cleanly.
        if cfg.script.is_none() && cfg.trace_out.is_none() {
            return;
        }
    }

    if let Err(err) = run_session(&cfg) {
        let _ = writeln!(io::stderr(), "coffee error: {err}");
    }
}

fn fs_canonicalize_or_keep(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}
