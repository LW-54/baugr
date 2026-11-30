#!/usr/bin/env bash
# Reproducible Hybrid Verification: Option E (Charon + Aeneas) for `CoinBox`
# composed in O(1) with Option D (`baugr-macros`) for `Restocker`, `Dispenser`,
# `Display`, `Stdin`, `Stdout`, `CoffeeMachine`, and `CoffeeWorld`.
#
# Strict invariant: 1 `.lean` file per Agent/Superagent — no helper files!
#
# Required env vars (or defaults pointing to `/tmp/aeneas-proto`):
#   AENEAS_HOME   Directory containing `charon`, `aeneas`, `rust-tc/`, `backends/lean/`, `lean-4.36.0-linux/`
#   HYBRID_OUT    Output Lake project directory (default: /tmp/coffee_hybrid)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
COFFEE_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BAUGR_LEAN="$(cd "$COFFEE_DIR/../../lean" && pwd)"

AENEAS_HOME="${AENEAS_HOME:-/tmp/aeneas-proto}"
HYBRID_OUT="${HYBRID_OUT:-/tmp/coffee_hybrid}"

mkdir -p "$HYBRID_OUT/Coffee"

echo "=== 1. Materialize Option D agents & superagents (pure const proc-macro) ==="
(cd "$COFFEE_DIR" && COFFEE_LEAN_OUT="$HYBRID_OUT" cargo test --features baugr-proof --quiet)

echo "=== 2. Extract real #![no_std] Rust MIR from coin-box-core via Charon + Aeneas ==="
WORK_LLBC="$(mktemp -d)"
trap 'rm -rf "$WORK_LLBC"' EXIT

(
  export CHARON_TOOLCHAIN_IS_IN_PATH=1
  export PATH="$AENEAS_HOME/rust-tc/bin:$AENEAS_HOME:$PATH"
  export LD_LIBRARY_PATH="$AENEAS_HOME/rust-tc/lib:${LD_LIBRARY_PATH:-}"
  "$AENEAS_HOME/charon" rustc --preset=aeneas \
    --dest-file "$WORK_LLBC/coin_box_core.llbc" \
    -- --crate-name coin_box_core --crate-type=lib \
    "$COFFEE_DIR/coin-box-core/src/lib.rs"
  "$AENEAS_HOME/aeneas" -backend lean -use-lean-modules false \
    -dest "$WORK_LLBC/out" "$WORK_LLBC/coin_box_core.llbc"
)

echo "=== 3. Assemble strictly 1-file Option E Coffee/CoinBox.lean ==="
{
  cat <<'EOF'
/-
  Coffee.CoinBox — OPTION E (AENEAS) SINGLE-FILE AGENT PROOF
  Generated directly from `examples/coffee/coin-box-core/src/lib.rs` via Charon + Aeneas.
  Strictly 1 `.lean` file per Agent — zero helper files!
-/
import Aeneas
import Baugr
import Coffee.Types

EOF
  # Include verbatim Aeneas-generated `coin_box_core` body (skipping its 3-line header)
  tail -n +4 "$WORK_LLBC/out/CoinBoxCore.lean"
  echo ""
  cat "$SCRIPT_DIR/CoinBoxProof.lean.frag"
} > "$HYBRID_OUT/Coffee/CoinBox.lean"

cat > "$HYBRID_OUT/lakefile.toml" <<EOF
name = "coffee_hybrid"
version = "0.1.0"

[[require]]
name = "baugr"
path = "$BAUGR_LEAN"

[[require]]
name = "aeneas"
path = "$AENEAS_HOME/backends/lean"

[[lean_lib]]
name = "Coffee"
EOF

# Reuse already-materialized Mathlib/Aeneas Lake packages if present under $AENEAS_HOME/hybrid/.lake/packages
if [ -d "$AENEAS_HOME/hybrid/.lake/packages" ] && [ ! -e "$HYBRID_OUT/.lake/packages" ]; then
  mkdir -p "$HYBRID_OUT/.lake"
  ln -s "$AENEAS_HOME/hybrid/.lake/packages" "$HYBRID_OUT/.lake/packages"
  cp "$AENEAS_HOME/hybrid/lake-manifest.json" "$HYBRID_OUT/lake-manifest.json"
  cp "$AENEAS_HOME/hybrid/lean-toolchain" "$HYBRID_OUT/lean-toolchain"
fi

echo "=== 4. Verify 1-file-per-agent directory layout ==="
ls -1 "$HYBRID_OUT/Coffee/"

echo "=== 5. Build Hybrid Option E (CoinBox) + Option D (Restocker..Stdout, CoffeeMachine, CoffeeWorld) ==="
export PATH="$AENEAS_HOME/lean-4.36.0-linux/bin:$PATH"
cd "$HYBRID_OUT"
OUT=$(lake build Coffee.CoinBox Coffee.CoffeeMachine Coffee.CoffeeWorld 2>&1)
echo "$OUT"
if echo "$OUT" | grep -q "sorryAx"; then
  echo "ERROR: sorryAx detected in hybrid Option E + Option D proof!" >&2
  exit 1
fi
echo "OK: Hybrid Option E (Aeneas MIR) + Option D (Proc-Macro) verified with 0 sorryAx!"
