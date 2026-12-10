#!/bin/sh
# Experiment 007, revision 4: build and check everything in this repository.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and checks everything
#   SKIP_CACHE=1 ./verify.sh  skips the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0 and the last line "== done: all checks passed ==".  Each step
# stops the script with exit status 1 (and a line "== stopped: ... ==") if it fails:
#   1  scan of the Lean sources of this repository for constructs that would weaken a proof
#      (sorry, axiom, native_decide, ...; comments and strings are skipped)
#   2  the generated files Decode/Audit.lean, DecodeUpstream/Bridge.lean and
#      DecodeUpstream/Audit.lean are up to date (verify_generated.py)
#   3  numerical tests: the four programs in code/ print exactly the outputs in expected/
#      (verify_numerics.py)
#   4  the dependencies in .lake/packages are at the commits of lake-manifest.json, and the two
#      announced statement files are unmodified (tools/check_pins.py)
#   5  `lake build` (the default target `Decode`, which is what the certXiv replay builds)
#      succeeds, and its output mentions neither `sorry` nor an error (tools/check_build_log.py)
#   6  axiom report of the library `Decode`: every theorem of the five proof files depends on a
#      subset of propext, Classical.choice, Quot.sound (tools/check_axioms.py)
#   7  `lake build DecodeUpstream` (the bridge to the announced statement files) succeeds; the
#      only lines of its output that mention `sorry` are Lean's two warnings about the announced
#      placeholders `statement` and the two lines that print their axioms
#   8  axiom report of the library `DecodeUpstream`: every theorem of the bridge depends on a
#      subset of the same three axioms; the 31 main statements in their form up to revision 3
#      and the announced definitions are printed exactly as in revision 2
#      (tools/compare_rev3.py, against reference/axioms_rev2_2026-12-09.log)
#   9  kernel replay of every compiled module that holds declarations (leanchecker); if
#      leanchecker cannot be run, the script stops with exit status 1
#
# The outputs of steps 5 to 8 are also kept in logs/run/ (not under version control).  At most
# LEAN_NUM_THREADS threads are used (default 4).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
MODS="Decode/Height.lean Decode/Sharp.lean Decode/SharpReal.lean Decode/Decoding.lean Decode/Tail.lean"
LEAN_SRC="Decode.lean Decode/Hypotheses.lean $MODS Decode/Audit.lean DecodeUpstream.lean DecodeUpstream/Bridge.lean DecodeUpstream/Audit.lean"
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
sha256 lean-toolchain lakefile.toml lake-manifest.json certxiv.json $LEAN_SRC verify.sh \
  verify_generated.py verify_numerics.py tools/*.py tools/*.sh code/*.py expected/*.txt \
  reference/*.log

echo "== 1. scan for forbidden constructs =="
python3 tools/scan_forbidden.py $LEAN_SRC || stop "a Lean source contains a forbidden construct"

echo "== 2. generated files =="
python3 verify_generated.py || stop "a generated file is out of date"

echo "== 3. numerical tests =="
python3 verify_numerics.py || stop "a numerical test failed"

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  echo "== fetching dependencies and Mathlib cache =="
  lake exe cache get
fi

echo "== 4. pinned dependencies =="
python3 tools/check_pins.py || stop "the dependencies are not those pinned"

echo "== 5. build of the default target (lake build) =="
lake build > "$RUN/build.txt" 2>&1 || { cat "$RUN/build.txt"; stop "lake build failed"; }
cat "$RUN/build.txt"
python3 tools/check_build_log.py "$RUN/build.txt" ||
  stop "the output of lake build mentions sorry or an error"

echo "== 6. axiom report of the library Decode (Decode/Audit.lean) =="
lake env lean Decode/Audit.lean > "$RUN/axioms_report.txt" 2>&1 ||
  { cat "$RUN/axioms_report.txt"; stop "Decode/Audit.lean failed"; }
cat "$RUN/axioms_report.txt"
python3 tools/check_axioms.py Decode007 "$RUN/axioms_report.txt" $MODS ||
  stop "the axiom check of the library Decode failed"

echo "== 7. build of the bridge (lake build DecodeUpstream) =="
lake build DecodeUpstream > "$RUN/build_upstream.txt" 2>&1 ||
  { cat "$RUN/build_upstream.txt"; stop "lake build DecodeUpstream failed"; }
cat "$RUN/build_upstream.txt"
python3 tools/check_build_log.py --upstream "$RUN/build_upstream.txt" ||
  stop "the output of lake build DecodeUpstream mentions an unexpected sorry or an error"

echo "== 8. axiom report of the bridge (DecodeUpstream/Audit.lean), comparison with revision 2 =="
lake env lean DecodeUpstream/Audit.lean > "$RUN/axioms_report_upstream.txt" 2>&1 ||
  { cat "$RUN/axioms_report_upstream.txt"; stop "DecodeUpstream/Audit.lean failed"; }
cat "$RUN/axioms_report_upstream.txt"
python3 tools/check_axioms.py Decode007.Upstream "$RUN/axioms_report_upstream.txt" \
  DecodeUpstream/Bridge.lean || stop "the axiom check of the library DecodeUpstream failed"
python3 tools/compare_rev3.py reference/axioms_rev2_2026-12-09.log "$RUN/axioms_report.txt" \
  "$RUN/axioms_report_upstream.txt" || stop "the statements differ from those of revision 2"

echo "== 9. kernel replay of the compiled modules (leanchecker) =="
# leanchecker replays every declaration of the listed modules through the kernel, on top of the
# environment given by their imports (the imports themselves, i.e. Mathlib and the two announced
# statement files, are loaded and not replayed).  It prints one line per module with -v and
# exits with a non-zero status on any problem, also if it cannot be run at all.
if lake env leanchecker -v Decode.Hypotheses Decode.Height Decode.Sharp Decode.SharpReal \
     Decode.Decoding Decode.Tail DecodeUpstream.Bridge
then
  echo "leanchecker: OK"
else
  stop "the kernel replay did not succeed"
fi
date -u +"%Y-%m-%dT%H:%M:%SZ"
echo "== done: all checks passed =="
