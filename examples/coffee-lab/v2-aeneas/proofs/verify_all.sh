#!/usr/bin/env bash
# Implementation 2 (`v2-aeneas`) End-to-End Verification Script:
#   1. Runs Charon + Aeneas on `v2-aeneas/core/src/lib.rs` (ALL 4 pure agents in Rust MIR)
#   2. Stages a Lake project reusing cached Mathlib/Aeneas packages under $AENEAS_HOME
#   3. Compiles ALL 6 independent per-agent `.lean` proofs + 2 O(1) superagent compositions
#   4. Fails immediately if ANY `sorryAx` or compiler warning appears!
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
V2_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BAUGR_LEAN="$(cd "$V2_DIR/../../../lean" && pwd)"

AENEAS_HOME="${AENEAS_HOME:-/tmp/aeneas-proto}"
BUILD_OUT="${V2_BUILD_OUT:-/tmp/coffee_lab_v2_build}"

mkdir -p "$BUILD_OUT/CoffeeV2"

echo "=== 1. Extract ALL 4 Rust agents from v2-aeneas/core/src/lib.rs via Charon + Aeneas ==="
WORK_LLBC="$(mktemp -d)"
trap 'rm -rf "$WORK_LLBC"' EXIT

(
  export CHARON_TOOLCHAIN_IS_IN_PATH=1
  export PATH="$AENEAS_HOME/rust-tc/bin:$AENEAS_HOME:$PATH"
  export LD_LIBRARY_PATH="$AENEAS_HOME/rust-tc/lib:${LD_LIBRARY_PATH:-}"
  "$AENEAS_HOME/charon" rustc --preset=aeneas \
    --dest-file "$WORK_LLBC/coffee_aeneas_core.llbc" \
    -- --crate-name coffee_aeneas_core --crate-type=lib \
    "$V2_DIR/core/src/lib.rs"
  "$AENEAS_HOME/aeneas" -backend lean -use-lean-modules false \
    -dest "$WORK_LLBC/out" "$WORK_LLBC/coffee_aeneas_core.llbc"
)

cp "$WORK_LLBC/out/CoffeeAeneasCore.lean" "$BUILD_OUT/CoffeeAeneasCore.lean"
cp "$SCRIPT_DIR/CoffeeV2/"*.lean "$BUILD_OUT/CoffeeV2/"

# Stage an isolated copy of Baugr's Lean sources so Lean 4.36 never overwrites
# Lean 4.35 `.olean` artifacts in `$BAUGR_LEAN/.lake`.
mkdir -p "$BUILD_OUT/baugr-lean"
cp "$BAUGR_LEAN/lakefile.toml" "$BAUGR_LEAN/Baugr.lean" "$BUILD_OUT/baugr-lean/"
rm -rf "$BUILD_OUT/baugr-lean/Baugr"
cp -r "$BAUGR_LEAN/Baugr" "$BUILD_OUT/baugr-lean/Baugr"

cat > "$BUILD_OUT/lakefile.toml" <<EOF
name = "coffee_v2_aeneas"
version = "0.1.0"

[[require]]
name = "baugr"
path = "baugr-lean"

[[require]]
name = "aeneas"
path = "$AENEAS_HOME/backends/lean"

[[lean_lib]]
name = "CoffeeAeneasCore"

[[lean_lib]]
name = "CoffeeV2"
EOF

if [ -d "$AENEAS_HOME/hybrid/.lake/packages" ] && [ ! -e "$BUILD_OUT/.lake/packages" ]; then
  mkdir -p "$BUILD_OUT/.lake"
  ln -s "$AENEAS_HOME/hybrid/.lake/packages" "$BUILD_OUT/.lake/packages"
  cp "$AENEAS_HOME/hybrid/lake-manifest.json" "$BUILD_OUT/lake-manifest.json"
  cp "$AENEAS_HOME/hybrid/lean-toolchain" "$BUILD_OUT/lean-toolchain"
fi

echo "=== 2. Verify all 6 per-agent proofs + O(1) CoffeeMachine & CoffeeWorld compositions ==="
export PATH="$AENEAS_HOME/lean-4.36.0-linux/bin:$PATH"
cd "$BUILD_OUT"
set +e
OUT=$(lake build \
  CoffeeV2.Restocker \
  CoffeeV2.CoinBox \
  CoffeeV2.Dispenser \
  CoffeeV2.Display \
  CoffeeV2.Stdin \
  CoffeeV2.Stdout \
  CoffeeV2.CoffeeMachine \
  CoffeeV2.CoffeeWorld 2>&1)
RC=$?
set -e
echo "$OUT"
if [ "$RC" -ne 0 ]; then
  exit "$RC"
fi

if echo "$OUT" | grep -q "sorryAx"; then
  echo "ERROR: sorryAx detected!" >&2
  exit 1
fi
if echo "$OUT" | grep -q "warning:"; then
  echo "ERROR: Lean compiler warning detected!" >&2
  exit 1
fi

echo "OK: v2-aeneas ALL 4 Rust-MIR agents + 2 I/O agents + O(1) superagents verified (0 sorryAx, 0 warnings)!"
