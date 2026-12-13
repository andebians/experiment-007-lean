#!/bin/sh
# Full verification for the single root package. Run from a clean checkout.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p logs/run
git rev-parse HEAD
lean --version
python3 -B verify_generated.py
python3 -B verify_numerics.py
python3 -B verify_abc.py
if [ "${SKIP_FETCH:-0}" != 1 ]; then lake exe cache get; fi
lake build
report() {
  lake env lean "$1.lean" > "logs/run/$1.txt" || { cat "logs/run/$1.txt"; exit 1; }
}
mkdir -p logs/run/Decode
report Decode/Audit
report Audit5
report Cutoffs
python3 tools/check_axioms.py Decode007 logs/run/Decode/Audit.txt Decode/Height.lean Decode/Sharp.lean Decode/SharpReal.lean Decode/Decoding.lean Decode/Tail.lean
python3 tools/check_axioms.py Decode007 logs/run/Audit5.txt Decode5/*.lean
python3 tools/check_axioms.py Decode007.Formal logs/run/Audit5.txt Decode5OAI.lean
python3 tools/check_axioms.py Decode007.Formal logs/run/Cutoffs.txt Cutoffs.lean
# Check the upstream entry point as well as the project theorems.
python3 tools/check_axioms.py OAI.NumberTheory.ABC.Effective logs/run/Audit5.txt Audit5.lean
lake env leanchecker -v Decode Decode5 Decode5OAI Cutoffs Audit5 OAI > logs/run/kernel.txt 2>&1 ||
  { tail -30 logs/run/kernel.txt; exit 1; }
echo "Kernel replay passed. See logs/run/kernel.txt"
