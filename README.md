# Baugr

A minimal, formally verified `#![no_std]` Rust + Lean 4 library for **Promise Theory** and **Semantic Spacetime $\gamma(3,4)$**.

[Interactive Studio (GPUI Web)](https://lw-54.github.io/baugr/) · [Paper (PDF)](https://lw-54.github.io/baugr/baugr.pdf) · [Examples](examples/) · [Lean 4 Proofs](lean/Baugr/) · [License](LICENSE)

Baugr models voluntary coordination between autonomous agents directly around the concrete open-body type `Promise<A, B, V>`—so every promise is implemented independently with its own payload type `B` (zero monolithic `PromiseKind` enum, zero monolithic domain `Body` enum, zero central `BodyAlgebra`)—paired with mechanically enforced `Polarity::{Plus, Minus}` and bilateral `target` binding (Bergstra–Burgess Conditional Promise Law `+b | -c`), plain `BTreeSet` visibility `scope` (`with_scope`), arbitrary subjective observer assessments `α(observer, promise) -> V`, typed `PromiseHandle<B>`, recursive opaque containment chambers with $O(1)$ wall checks, single-pass acyclic stratification (`PromiseGraph<A, V>`), and strict $\gamma(3,4)$ causal geometry. Ships with zero runtime dependencies, `#![forbid(unsafe_code)]`, and **27 zero-`sorryAx` Lean 4 theorems** guaranteeing **Non-Coercion & Target Enforcement**, **Opaque-Chamber Boundary Integrity**, **Reverse Light-Cone Locality** (for any assessment type `V`), and **Order Independence** (with zero closed timelike curves).

## Try It

```bash
cargo run --example microgrid  # voltage-aware multi-bank N-priority microgrid (Conditional Promise Law, partial P1 grant, failover, silent auditor)
cargo run --example raft       # opaque Raft superagent 2-of-3 quorum emergence, blocked piercing & light cone
cargo run --example tenancy    # exclusive port leasing with continuous trust α ∈ [0,1], bilateral binding & blocked untargeted hijack
just demo                      # interactive GPUI 8-chapter tutorial & microgrid studio natively (UI = Agent::UiConsole)
just demo-web                  # serve the same GPUI studio in your browser via WebAssembly (gpui_web + Trunk)
```

## Verify & Docs

```bash
cargo test                     # unit, domain, purity, property tests & doctests
cargo doc --no-deps --open     # local API reference
just lean                      # Lean 4 build + 0-sorryAx audit (27 theorems)
just drt                       # 500-case non-boolean Rust ↔ Lean oracle DRT
nix flake check -L             # full hermetic verification suite (7 checks)
```
