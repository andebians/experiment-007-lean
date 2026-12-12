#!/usr/bin/env python3
"""Statement-level comparison of OpenAI's effective abc theorem with its challenge file.

    python3 tools/compare_challenge.py OUTDIR

OpenAI's repository states the theorems of `OAI.NumberTheory.ABC.Effective.Main` a second time,
with `sorry` proofs, in `ComparatorChallenges/EffectiveABC.lean`; its comparator (which needs
Linux) checks that the solution proves exactly these statements.  This script does a weaker,
portable check: it elaborates two small Lean files, one importing the solution module and one
importing the challenge module, which print (with `pp.all`) the twelve definitions of the
challenge file and the types of its six theorems.  The check succeeds iff both runs succeed,
print 18 entries each, and the two outputs are identical.  The outputs are kept in OUTDIR.
"""
import os
import subprocess
import sys

NS = "OAI.NumberTheory.ABC"
DEFS = ["radical"] + ["Effective." + d for d in [
    "eta", "wittLength", "digitCount", "heightThreshold", "cutoff", "RawTriple", "Admissible",
    "cut", "ratio", "optimum", "multipliers"]]
THMS = ["Effective." + t for t in [
    "log_radical_bound", "explicit_abc_bound", "strict_cutoff", "optimal_multiplier",
    "primrec_maximizers", "primrec_optimum"]]
MODULES = {"solution": "OAI.NumberTheory.ABC.Effective.Main",
           "challenge": "ComparatorChallenges.EffectiveABC"}


def source(module):
    lines = ["import " + module, "set_option pp.all true", "set_option format.width 120"]
    lines += ["#print %s.%s" % (NS, d) for d in DEFS]
    lines += ["#check @%s.%s" % (NS, t) for t in THMS]
    return "\n".join(lines) + "\n"


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    texts = {}
    for key, module in MODULES.items():
        path = os.path.join(out, "Print_%s.lean" % key)
        with open(path, "w", encoding="utf-8") as f:
            f.write(source(module))
        r = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True)
        texts[key] = r.stdout + r.stderr
        with open(os.path.join(out, "print_%s.txt" % key), "w", encoding="utf-8") as f:
            f.write(texts[key])
        if r.returncode != 0 or "error" in texts[key].lower():
            print("the run for the %s module failed:" % key)
            print(texts[key])
            return 1
    if texts["solution"] != texts["challenge"]:
        import difflib
        sys.stdout.writelines(difflib.unified_diff(
            texts["challenge"].splitlines(True), texts["solution"].splitlines(True),
            "challenge", "solution"))
        print("the printed statements differ")
        return 1
    print("challenge and solution print identical statements (%d definitions, %d theorems, "
          "%d lines; the outputs are in OUTDIR)" % (len(DEFS), len(THMS),
                                                         len(texts["solution"].splitlines())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
