# Baugr

A minimal, formally verified `#![no_std]` Rust + Lean 4 library for **Promise Theory** and **Semantic Spacetime $\gamma(3,4)$**.

[Paper (PDF)](https://lw-54.github.io/baugr/baugr.pdf) · [Examples](examples/) · [Lean 4 Proofs](lean/Baugr/) · [License](LICENSE)

Baugr models voluntary coordination between autonomous agents directly around the concrete type `Promise<A, B, V>`—so every promise is implemented independently with its own payload type `B` (zero monolithic `PromiseKind` enum, zero monolithic domain `Body` enum, zero central `BodyAlgebra`)—paired with `Polarity::{Plus, Minus}`, plain `BTreeSet` targets and visibility scopes, arbitrary subjective observer assessments `α(observer, promise) -> V`, typed `PromiseHandle<B>`, recursive opaque containment chambers with $O(1)$ wall checks, single-pass acyclic stratification (`PromiseGraph<A, V>`), and strict $\gamma(3,4)$ causal geometry. Ships with zero runtime dependencies, `#![forbid(unsafe_code)]`, and **25 zero-`sorryAx` Lean 4 theorems** guaranteeing **Non-Coercion**, **Opaque-Chamber Boundary Integrity**, **Reverse Light-Cone Locality** (for any assessment type `V`), and **Order Independence** (with zero closed timelike curves).

## Try It

```bash
cargo run --example microgrid  # modular voltage-aware multi-bank N-priority microgrid, partial P1 grant, residual draw, failover & auditor
cargo run --example raft       # opaque Raft superagent 2-of-3 quorum, blocked piercing & light cone
cargo run --example tenancy    # exclusive port leasing with continuous trust α ∈ [0,1] & silent-listener auditor
```

## Verify & Docs

```bash
cargo test                     # unit, domain, purity, property tests & doctests
cargo doc --no-deps --open     # local API reference
just lean                      # Lean 4 build + 0-sorryAx audit (25 theorems)
just drt                       # 500-case non-boolean Rust ↔ Lean oracle DRT
nix flake check -L             # full hermetic verification suite (7 checks)
```
