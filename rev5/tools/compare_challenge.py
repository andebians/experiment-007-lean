#!/usr/bin/env python3
"""Statement-level comparison of OpenAI's effective abc theorem with its challenge file.

    python3 tools/compare_challenge.py OUTDIR
    python3 tools/compare_challenge.py --four OUTDIR

With --four the same check is made for the four-term theorem `minimal_four_term_exception`
(solution module `OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException`, challenge file
`ComparatorChallenges/MinimalFourTermException.lean`, fetched only with OAI_FOUR=1): the 55
definitions of the challenge file, its six instances (declared without names; Lean names them
`instFieldK`, `instCharZeroK`, `Curve.instFieldFn`, `Curve.instAlgebraKFn`,
`Curve.instAlgebraCoordRingFn`, and the local instance `Effective.realCharZero`), whose bodies
the printed definitions refer to only by name, and the type of its one theorem.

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


V = "OAI.NumberTheory.Vojta"
T = "OAI.NumberTheory.Transcendence"
F4 = V + ".Unbounded.Four"
DEFS_FOUR = (
    [V + ".normalizedLogDiscriminant", V + ".Unbounded.cost", V + ".Unbounded.radical",
     T + ".qbar", T + ".Arith.jointDegree", T + ".Arith.projectiveHeight"]
    + [T + ".Effective." + d for d in [
        "RatCode", "decodeRat", "AlgCode", "ComplexCode", "decodeCoeff", "AlgCode.describes",
        "decodeAlg", "mkAlgComplex", "decodeComplex", "PolyCode", "decodePoly"]]
    + [F4 + "." + d for d in [
        "AlgebraicNumbers", "K", "dataK", "toQbar", "Poly", "coords", "U", "locus", "PlaneCurve",
        "Curve", "Curve.m", "Curve.ideal", "Curve.CoordRing", "Curve.Fn",
        "Curve.coordinateFractionField", "Curve.\u03c7", "Curve.f", "Place", "Divisor", "deg",
        "space", "ell", "genus", "marks", "Num", "hgt", "rad", "Curve.g", "Curve.r", "Box", "bad",
        "exceptional", "equation", "Closed", "Estimate", "Forced", "Smallest", "CanCompute"]])
INSTS_FOUR = [F4 + "." + d for d in [
    "instFieldK", "instCharZeroK", "Curve.instFieldFn", "Curve.instAlgebraKFn",
    "Curve.instAlgebraCoordRingFn"]] + [T + ".Effective.realCharZero"]
THMS_FOUR = [V + ".Unbounded.minimal_four_term_exception"]
MODULES_FOUR = {"solution": "OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException",
                "challenge": "ComparatorChallenges.MinimalFourTermException"}


def source(module, defs, thms):
    lines = ["import " + module, "set_option pp.all true", "set_option format.width 120"]
    lines += ["#print %s" % d for d in defs]
    lines += ["#check @%s" % t for t in thms]
    return "\n".join(lines) + "\n"


def main():
    args = sys.argv[1:]
    insts = []
    if args and args[0] == "--four":
        defs, insts, thms, modules = DEFS_FOUR, INSTS_FOUR, THMS_FOUR, MODULES_FOUR
        args = args[1:]
    else:
        defs = ["%s.%s" % (NS, d) for d in DEFS]
        thms = ["%s.%s" % (NS, t) for t in THMS]
        modules = MODULES
    out = args[0]
    os.makedirs(out, exist_ok=True)
    texts = {}
    for key, module in modules.items():
        path = os.path.join(out, "Print_%s.lean" % key)
        with open(path, "w", encoding="utf-8") as f:
            f.write(source(module, defs + insts, thms))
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
    counts = "%d definitions, " % len(defs)
    if insts:
        counts += "%d instances, " % len(insts)
    print("challenge and solution print identical statements (%s%d theorems, "
          "%d lines; the outputs are in OUTDIR)" % (counts, len(thms),
                                                    len(texts["solution"].splitlines())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
