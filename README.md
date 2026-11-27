# Baugr

A minimal, formally verified `#![no_std]` Rust + Lean 4 library for **Promise Theory** and **Semantic Spacetime $\gamma(3,4)$**.

[Paper (PDF)](https://lw-54.github.io/baugr/baugr.pdf) · [Examples](examples/) · [Lean 4 Proofs](lean/Baugr/) · [License](LICENSE)

Baugr models voluntary coordination between autonomous agents—including exact Bergstra–Burgess 4-tuple promises with unified static, conditional, and value-derived body specifications (`±b`, `±b | C`, `±f(obs)`), two irreducible local observations (`Obs::Promise`, `Obs::Bindings`), flat counting conditions (`Count`, `AtLeast`, `Not`), recursive opaque superagents with $O(1)$ chamber membership, and strict $\gamma(3,4)$ causal geometry. Zero runtime dependencies, `#![forbid(unsafe_code)]`, and 31 zero-`sorryAx` Lean 4 theorems guarantee **Opaque-Chamber Equivalence**, **Non-Coercion**, **Event-Horizon Boundary Integrity**, **Reverse Light-Cone Locality**, and **Stratification Independence** for every expressible system.

## Try It

```bash
cargo run --example microgrid  # opaque 2-of-3 battery bank, +f(obs) priority grants, -f(obs) residual draw & failover
cargo run --example raft       # opaque Raft superagent quorum, blocked piercing & light cone
cargo run --example tenancy    # Burgess tenancy, exclusive port leasing & silent-listener scopes via pure ±f(obs)
```

## Verify & Docs

```bash
cargo test                     # unit, domain, purity, property tests & doctests
cargo doc --no-deps --open     # local API reference
just lean                      # Lean 4 build + 0-sorryAx audit (31 theorems)
just drt                       # 500-case value-derived Rust ↔ Lean oracle DRT
nix flake check -L             # full hermetic verification suite (7 checks)
```
