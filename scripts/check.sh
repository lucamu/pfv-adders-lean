#!/usr/bin/env bash
# Check every result of the repository: build the proofs, check the axioms,
# rerun the empirical cross-check with the in-house BDD package and with
# CUDD. Stops at the first failure. CUDD comes from the `dd` wheel, installed
# into the local virtual environment .venv on the first run.
#
# Usage: scripts/check.sh [max_log2_n]   (default 8, i.e. n = 4 … 256;
#                                         10 reproduces the paper, ~6 min)
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
K="${1:-8}"
OUT="$(mktemp -d)"

echo "== 1/4 lake build"
lake exe cache get > /dev/null
lake build
echo "== 2/4 axiom check"
lake env lean scripts/CheckAxioms.lean
echo "== 3/4 cross-check, n up to 2^$K (output in $OUT)"
python3 experiments/e5_crosscheck.py "$K" "$OUT" > "$OUT/log.txt"
tail -n 12 "$OUT/log.txt"
echo "== 4/4 cross-check on CUDD, n up to 2^$K"
if ! .venv/bin/python -c "import dd.cudd" 2> /dev/null; then
  python3 -m venv .venv
  .venv/bin/pip install -q -r experiments/requirements.txt
fi
.venv/bin/python experiments/e5_cudd.py "$K" "$OUT" > "$OUT/log_cudd.txt"
tail -n 12 "$OUT/log_cudd.txt"
echo "== all checks passed"
