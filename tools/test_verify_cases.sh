#!/bin/sh
# Test of verify.sh in five runs (revision 4 of experiment 007; adapted from
# experiments/007/lean/tools/test_verify_cases.sh of andebians/math-experiments, which was added on
# 9 December 2026 with the technical correction of verify.sh). Run it after a successful
# ./verify.sh in this repository, so that .lake/ holds the dependencies and the build:
#
#   tools/test_verify_cases.sh SCRIPT WORKDIR
#
# SCRIPT is the verify.sh to be tested (./verify.sh, or an earlier version taken from git),
# WORKDIR a new directory outside the repository (its parent directory must exist). If an
# argument is refused, the script exits with status 2 before it creates anything. Each case runs
# SCRIPT with SKIP_CACHE=1 in its own copy of the repository:
#
#   case 1   the repository as it is: every check succeeds
#   case 2   a theorem `False`, "proved" by `True.intro`, is added to Decode/Tail.lean without
#            the kernel check (option debug.skipKernelTC, set by a metaprogram that the source
#            scan does not recognise); the build and the axiom report do not show it, the kernel
#            replay does
#   case 3a  the toolchain has no leanchecker: a copy of the toolchain without bin/leanchecker in
#            a separate HOME and ELAN_HOME (WORKDIR/case3_home), with the elan proxy for
#            leanchecker as elan installs it, and a PATH without other Lean tools (python3, git
#            and shasum are linked into WORKDIR/case3_bin)
#   case 3b  as 3a, without the elan proxy, so that no program leanchecker can be found at all
#   case 4   a theorem `False` whose proof is `sorryAx False false` is added to Decode/Tail.lean
#            by a metaprogram (which the source scan does not recognise, and which the generated
#            axiom report does not list); Lean reports a declaration that uses `sorry`, and the
#            check of the output of lake build stops the script
#
# Expected of a correct verify.sh: in case 1 exit status 0, the line "leanchecker: OK" and the
# last line "== done: all checks passed =="; in the other runs a non-zero exit status and neither
# of the two success lines (no line "leanchecker: OK" and no line containing "all checks passed").
# A run counts only if its output shows that the build succeeded and, in cases 2 to 4, that the
# defect of the case occurred: the kernel error of the replay (2), the error of elan about the
# missing leanchecker (3a), the error of lake that it could not run leanchecker, or the message of
# an earlier version that leanchecker was not found (3b), Lean's warning that a declaration uses
# `sorry` (4).
# For each run the script prints its exit status, whether the output contains a success line,
# the lines of the output about leanchecker, the kernel, sorry and errors, and the last line
# (with the path of WORKDIR printed as WORKDIR), and the verdict; at the end a summary. Exit
# status 0 if every run was as expected, 1 otherwise.
#
# Before a case is set up, `lake build --no-build` must find its copy up to date, so that no case
# rebuilds Mathlib. The copies are copy-on-write clones where the file system offers them (cp -c
# on APFS); otherwise each copy, and the copy of the toolchain in case 3, takes several gigabytes.
# The script refuses to go on if a copy shares a directory or file that a case changes with the
# repository, or if the copy has a symbolic link under .lake/build or Decode. The repository
# itself is not changed; elan records each copy in its list of known projects. WORKDIR is not
# removed afterwards; the full output of each run is in WORKDIR/caseN.log, neither abridged nor
# redacted (it can contain local paths, such as that of WORKDIR).
set -eu
usage="usage: tools/test_verify_cases.sh SCRIPT WORKDIR"
[ $# -eq 2 ] || { echo "$usage" >&2; exit 2; }
[ -f "$1" ] || { echo "no such file: $1" >&2; exit 2; }
d=$(cd -P "$(dirname "$1")" && pwd -P)
SCRIPT=$d/$(basename "$1")
PKG=$(cd -P "$(dirname "$0")/.." && pwd -P)
if [ -e "$2" ] || [ -L "$2" ]; then echo "$2 already exists" >&2; exit 2; fi
d=$(cd -P "$(dirname "$2")" 2>/dev/null && pwd -P) || {
  echo "the parent directory of $2 does not exist" >&2; exit 2; }
WORK=$d/$(basename "$2")
case "$WORK/" in "$PKG"/*) echo "WORKDIR must lie outside the package" >&2; exit 2 ;; esac
mkdir "$WORK"
ELAN_DIR=${ELAN_HOME:-"$HOME/.elan"}
export PATH="$ELAN_DIR/bin:$PATH"
TC=$(sed 's#^leanprover/lean4:#leanprover--lean4---#' "$PKG/lean-toolchain")

copy() {  # copy the directory $1 to the new path $2
  cp -cRp "$1" "$2" || { [ ! -e "$2" ] && cp -Rp "$1" "$2"; }
}

separate() {  # stop if the copy $1 shares with the package anything that a case changes
  for f in . .lake .lake/build Decode Decode/Tail.lean logs verify.sh; do
    if [ -L "$1/$f" ] || [ "$1/$f" -ef "$PKG/$f" ]; then
      echo "the copy $1 shares $f with the package; stopped" >&2
      exit 1
    fi
  done
  if [ -n "$(find "$1/.lake/build" "$1/Decode" -type l -print)" ]; then
    echo "the copy $1 has a symbolic link under .lake/build or Decode; stopped" >&2
    exit 1
  fi
}

failed=0; runs=0
run() {  # run SCRIPT for case $1 in the copy $2; further arguments are passed to env(1)
  n=$1; dir=$2; shift 2
  log=$WORK/case$n.log
  cp "$SCRIPT" "$dir/verify.sh"
  st=0
  (cd "$dir" && env "$@" SKIP_CACHE=1 sh ./verify.sh) > "$log" 2>&1 || st=$?
  if grep -qx 'leanchecker: OK' "$log" || grep -q 'all checks passed' "$log"; then
    seen=yes
  else
    seen=no
  fi
  shown=yes
  grep -q 'Build completed successfully' "$log" || shown=no
  case $n in
    4) grep -qF 'declaration uses `sorry`' "$log" ||
         grep -qF "declaration uses 'sorry'" "$log" || shown=no ;;
    2) grep -qF "(kernel) declaration type mismatch, 'Decode007.verifyTestIllTyped'" "$log" ||
         shown=no ;;
    3a) grep -qF 'does not have the binary' "$log" || shown=no ;;
    3b) grep -qF "could not execute external process 'leanchecker'" "$log" ||
          grep -qF 'leanchecker not found' "$log" || shown=no ;;
  esac
  if [ "$shown" = no ]; then
    verdict="NOT CONCLUSIVE (the output does not show the build and the defect of the case)"
  elif [ "$n" = 1 ]; then
    if [ "$st" -eq 0 ] && grep -qx 'leanchecker: OK' "$log" &&
       [ "$(tail -n 1 "$log")" = "== done: all checks passed ==" ]; then
      verdict="as expected"
    else
      verdict="NOT as expected"
    fi
  elif [ "$st" -ne 0 ] && [ "$seen" = no ]; then
    verdict="as expected"
  else
    verdict="NOT as expected"
  fi
  runs=$((runs + 1))
  [ "$verdict" = "as expected" ] || failed=$((failed + 1))
  echo "case $n: exit status $st; success line (\"leanchecker: OK\" or \"all checks passed\"): $seen"
  echo "  lines of the output about leanchecker, the kernel, sorry and errors, and the last line:"
  pat='leanchecker|\(kernel\)|could not execute|does not have the binary|^error|stopped|uses .sorry'
  { grep -E "$pat" "$log" || true
    tail -n 1 "$log" | sed 's/^/last: /'; } |
    W=$WORK awk '{ w = ENVIRON["W"]
                   while (w != "" && (i = index($0, w)) > 0)
                     $0 = substr($0, 1, i - 1) "WORKDIR" substr($0, i + length(w))
                   print "    " $0 }'
  echo "  verdict: $verdict"
}

echo "test of a verify.sh with sha256 $(shasum -a 256 < "$SCRIPT" | cut -c1-64)"
date -u +"%Y-%m-%dT%H:%M:%SZ"
for n in 1 2 3 4; do
  copy "$PKG" "$WORK/case$n"
  separate "$WORK/case$n"
  if ! (cd "$WORK/case$n" && lake build --no-build) > "$WORK/case${n}_nobuild.log" 2>&1; then
    echo "case $n: not run, the copy is not up to date (see case${n}_nobuild.log)"
    failed=$((failed + 1))
    continue
  fi
  case $n in
  1) run 1 "$WORK/case1" ;;
  2) cat >> "$WORK/case2/Decode/Tail.lean" <<'EOF'

/-! Test of verify.sh, case 2 (tools/test_verify_cases.sh): a theorem whose proof does not
type-check, added to the environment without the kernel check. -/
open Lean in
run_meta withOptions (fun o => o.setBool (`debug ++ `skipKernelTC) true) do
  addDecl (.thmDecl { name := `Decode007.verifyTestIllTyped, levelParams := [],
                      type := mkConst ``False, value := mkConst ``True.intro })
EOF
     run 2 "$WORK/case2" ;;
  3) home="$WORK/case3_home"; bin="$WORK/case3_bin"; src="$ELAN_DIR/toolchains/$TC"
     if [ ! -d "$src" ] || [ -L "$src" ]; then
       echo "case 3: $src is not a directory of its own; stopped" >&2; exit 1
     fi
     mkdir -p "$home/.elan/bin" "$home/.elan/toolchains" "$bin"
     for b in "$ELAN_DIR"/bin/*; do ln -s "$b" "$home/.elan/bin/$(basename "$b")"; done
     for t in python3 git shasum; do
       p=$(command -v "$t") || { echo "case 3: $t not found" >&2; exit 1; }
       ln -s "$p" "$bin/$t"
     done
     copy "$src" "$home/.elan/toolchains/$TC"
     if [ -L "$home/.elan/toolchains/$TC" ] ||
        [ "$home/.elan/toolchains/$TC/bin/leanchecker" -ef "$src/bin/leanchecker" ]; then
       echo "case 3: the copy of the toolchain shares bin/leanchecker with it; stopped" >&2; exit 1
     fi
     rm -f "$home/.elan/toolchains/$TC/bin/leanchecker"
     if [ -f "$ELAN_DIR/settings.toml" ]; then cp "$ELAN_DIR/settings.toml" "$home/.elan/"; fi
     if (cd "$WORK/case3" && env -i HOME="$home" ELAN_HOME="$home/.elan" \
           PATH="$home/.elan/bin:/usr/bin:/bin" lake build --no-build) > "$WORK/case3_nobuild2.log" 2>&1
     then
       run 3a "$WORK/case3" -i HOME="$home" ELAN_HOME="$home/.elan" PATH="$bin:/usr/bin:/bin:/usr/sbin:/sbin"
       rm -f "$home/.elan/bin/leanchecker"
       run 3b "$WORK/case3" -i HOME="$home" ELAN_HOME="$home/.elan" PATH="$bin:/usr/bin:/bin:/usr/sbin:/sbin"
     else
       echo "case 3: not run, the copied toolchain would make lake rebuild (see case3_nobuild2.log)"
       failed=$((failed + 1))
     fi ;;
  4) cat >> "$WORK/case4/Decode/Tail.lean" <<'EOF'

/-! Test of verify.sh, case 4 (tools/test_verify_cases.sh): a theorem whose proof is `sorryAx`,
added by a metaprogram. -/
open Lean in
run_meta addDecl (.thmDecl { name := `Decode007.verifyTestSorry, levelParams := [],
                             type := mkConst ``False,
                             value := mkApp2 (mkConst ``sorryAx [levelZero]) (mkConst ``False)
                                       (mkConst ``Bool.false) })
EOF
     run 4 "$WORK/case4" ;;
  esac
done
if [ "$failed" -eq 0 ] && [ "$runs" -gt 0 ]; then
  echo "== result: all $runs runs as expected =="
else
  echo "== result: $failed of the runs not as expected, not conclusive or not run =="
  exit 1
fi
