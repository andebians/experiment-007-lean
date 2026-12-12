#!/bin/sh
# Experiment 007, revision 5: build and check the subproject rev5/.
#
#   ./verify.sh                fetches the pinned files of openai/math and the Mathlib build cache
#                              (network needed), then builds and checks everything
#   SKIP_FETCH=1 ./verify.sh   uses oai/ and .lake/packages as they are (both are still checked)
#   OAI_REPLAY=1 ./verify.sh   additionally replays the 569 modules of openai/math through the
#                              kernel (about 11 minutes and 28 GB of memory on the machine of the
#                              recorded run)
#
# This subproject has its own toolchain (Lean 4.34.1, the version of openai/math) and does not
# change the root package of the repository (Lean 4.33.1, default target Decode).  Success
# criterion: exit status 0 and the last line "== done: all checks passed ==".  Each step stops the
# script with exit status 1 (and a line "== stopped: ... ==") if it fails:
#   1  scan of the new Lean sources for constructs that would weaken a proof
#      (../tools/scan_forbidden.py)
#   2  Audit5.lean is up to date (tools/gen_audit5.py)
#   3  numerical tests: code/check_maxform.py prints exactly expected/check_maxform_output.txt
#   4  the files of openai/math (tools/fetch_oai.sh, unless SKIP_FETCH=1), the Mathlib cache
#      (unless SKIP_FETCH=1) and the pins (tools/check_pins5.py)
#   5  lake build Decode Decode5 OAI Decode5OAI: the revision-4 proof files compiled with this
#      toolchain, the new libraries, and the closure of OpenAI's theorem; the output must not
#      mention sorry or an error (../tools/check_build_log.py)
#   6  axiom report (Audit5.lean): every theorem of Decode5 and Decode5OAI depends on a subset of
#      propext, Classical.choice, Quot.sound (../tools/check_axioms.py), and so does OpenAI's
#      theorem log_radical_bound
#   7  OpenAI's challenge file and the solution module print identical statements
#      (tools/compare_challenge.py; the challenge file itself uses sorry and is built only here)
#   8  kernel replay (leanchecker) of the ten compiled modules of Decode, Decode5 and Decode5OAI
#      that hold declarations, one module at a time (a name is a prefix for leanchecker)
#   9  only with OAI_REPLAY=1: kernel replay of all modules of the library OAI
# The outputs of steps 5 to 9 are kept in logs/run/ (not under version control).  At most
# LEAN_NUM_THREADS threads are used (default 4).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
SRC="Decode5.lean Decode5/MaxForm.lean Decode5/Tail.lean Decode5/Decoder.lean Decode5OAI.lean"
RUN=logs/run
mkdir -p "$RUN"

stop() {
  echo "== stopped: $1 =="
  exit 1
}

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi
}

echo "== environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "commit: $(git rev-parse HEAD 2>/dev/null || echo unknown)"
echo "lean-toolchain: $(cat lean-toolchain)"
echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
python3 --version
lake --version
lean --version

echo "== sources (sha256) =="
sha256 lean-toolchain lakefile.lean lake-manifest.json $SRC Audit5.lean verify.sh tools/*.py \
  tools/*.sh tools/oai_manifest.sha256 code/*.py expected/*.txt

echo "== 1. scan for forbidden constructs =="
python3 ../tools/scan_forbidden.py $SRC Audit5.lean ||
  stop "a Lean source contains a forbidden construct"

echo "== 2. generated file Audit5.lean =="
python3 tools/gen_audit5.py > "$RUN/Audit5.lean.expected"
cmp -s "$RUN/Audit5.lean.expected" Audit5.lean || stop "Audit5.lean is out of date"
echo "Audit5.lean is up to date"

echo "== 3. numerical tests =="
python3 code/check_maxform.py > "$RUN/check_maxform_output.txt"
cmp -s "$RUN/check_maxform_output.txt" expected/check_maxform_output.txt ||
  stop "code/check_maxform.py does not print expected/check_maxform_output.txt"
echo "code/check_maxform.py: output as expected ($(wc -l < expected/check_maxform_output.txt | tr -d ' ') lines)"

echo "== 4. openai/math files, Mathlib cache, pins =="
if [ "${SKIP_FETCH:-0}" != "1" ]; then
  sh tools/fetch_oai.sh || stop "the files of openai/math could not be fetched and checked"
  lake exe cache get || stop "the Mathlib cache could not be fetched"
fi
python3 tools/check_pins5.py || stop "the pins are not satisfied"

echo "== 5. build (lake build Decode Decode5 OAI Decode5OAI) =="
lake build Decode Decode5 OAI Decode5OAI > "$RUN/build.txt" 2>&1 ||
  { tail -50 "$RUN/build.txt"; stop "lake build failed"; }
grep -v '^✔' "$RUN/build.txt" || true
echo "($(grep -c '^✔' "$RUN/build.txt") lines 'Built ...' omitted; full output in $RUN/build.txt)"
python3 ../tools/check_build_log.py "$RUN/build.txt" ||
  stop "the output of lake build mentions sorry or an error"

echo "== 6. axiom report (Audit5.lean) =="
lake env lean Audit5.lean > "$RUN/axioms_report5.txt" 2>&1 ||
  { cat "$RUN/axioms_report5.txt"; stop "Audit5.lean failed"; }
cat "$RUN/axioms_report5.txt"
python3 ../tools/check_axioms.py Decode007 "$RUN/axioms_report5.txt" Decode5/MaxForm.lean \
  Decode5/Tail.lean Decode5/Decoder.lean || stop "the axiom check of Decode5 failed"
python3 ../tools/check_axioms.py Decode007.Formal "$RUN/axioms_report5.txt" Decode5OAI.lean ||
  stop "the axiom check of Decode5OAI failed"
grep -q "'OAI.NumberTheory.ABC.Effective.log_radical_bound' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  "$RUN/axioms_report5.txt" || stop "unexpected axioms of log_radical_bound"
echo "log_radical_bound: axioms [propext, Classical.choice, Quot.sound]"

echo "== 7. challenge file and solution module =="
lake build ComparatorChallenges > "$RUN/build_challenge.txt" 2>&1 ||
  { cat "$RUN/build_challenge.txt"; stop "the challenge file does not build"; }
python3 tools/compare_challenge.py "$RUN/compare_challenge" ||
  stop "the statements of the challenge file and the solution module differ"

echo "== 8. kernel replay of Decode, Decode5, Decode5OAI (leanchecker) =="
for m in Decode.Hypotheses Decode.Height Decode.Sharp Decode.SharpReal Decode.Decoding \
    Decode.Tail Decode5.MaxForm Decode5.Tail Decode5.Decoder Decode5OAI; do
  lake env leanchecker -v "$m" >> "$RUN/leanchecker5.txt" 2>&1 ||
    { tail -20 "$RUN/leanchecker5.txt"; stop "the kernel replay of $m did not succeed"; }
done
cat "$RUN/leanchecker5.txt"
echo "leanchecker: OK"

if [ "${OAI_REPLAY:-0}" = "1" ]; then
  echo "== 9. kernel replay of the library OAI (leanchecker) =="
  lake env leanchecker -v OAI > "$RUN/leanchecker_oai.txt" 2>&1 ||
    { tail -20 "$RUN/leanchecker_oai.txt"; stop "the kernel replay of OAI did not succeed"; }
  echo "$(grep -c '^replaying' "$RUN/leanchecker_oai.txt") modules replayed"
  echo "leanchecker OAI: OK"
fi
date -u +"%Y-%m-%dT%H:%M:%SZ"
echo "== done: all checks passed =="
