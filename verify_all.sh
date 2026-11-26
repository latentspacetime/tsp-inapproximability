#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="$HOME/.elan/bin:$HOME/Library/TinyTeX/bin/universal-darwin:$HOME/.local/bin:$PATH"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-4}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"

echo "=== [1/6] Python exact-rational verifiers (-I -O) ==="
python3 -I -O "$REPO_ROOT/verifiers/python/verify_tsp_105_104_exact.py" "$REPO_ROOT/certificates/cert_tsp_105_104.json"
python3 -I -O "$REPO_ROOT/verifiers/python/verify_atsp_66_65_exact.py" "$REPO_ROOT/certificates/cert_atsp_66_65.json"
python3 -I -O "$REPO_ROOT/verifiers/python/verify_kls_g3a_exact.py"

echo "=== [2/6] Offline Rust release builds & runs (pinned rustc 1.96.0) ==="
TMP_CARGO="$(mktemp -d)"
trap 'rm -rf "$TMP_CARGO"' EXIT
(cd "$REPO_ROOT/verifiers/rust/tsp_105_104" && CARGO_HOME="$TMP_CARGO" cargo build --release --locked --offline && ./target/release/verify_tsp_105_104 "$REPO_ROOT/certificates/cert_tsp_105_104.json")
(cd "$REPO_ROOT/verifiers/rust/atsp_66_65" && CARGO_HOME="$TMP_CARGO" cargo build --release --locked --offline && ./target/release/verify_atsp_66_65 "$REPO_ROOT/certificates/cert_atsp_66_65.json")

echo "=== [3/6] Lean 4 zero-dependency finite-certificate build (lean_kernel/) ==="
(cd "$REPO_ROOT/lean_kernel" && lake clean TspPhase3 && lake build)

echo "=== [4/6] Mechanical JSON == Lean named-field kernel equality check ==="
python3 -I -O "$REPO_ROOT/scripts/check_json_lean_eq.py"

echo "=== [5/6] Lean 4 + Mathlib formalization cold build (lean_mathlib/, Mathlib cache preserved) ==="
(cd "$REPO_ROOT/lean_mathlib" && lake clean MathForgeTsp && lake build)

echo "=== [6/6] Negative trap and mutation suite (26 traps + 2 controls) ==="
python3 -I -O "$REPO_ROOT/negative_traps/run_tsp_negative_traps.py"

echo "ALL TSP VERIFICATION CHECKS PASSED!"
