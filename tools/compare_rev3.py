#!/usr/bin/env python3
"""Compare the statements of revision 4 with those printed in revision 2.

    python3 tools/compare_rev3.py REFERENCE DECODE_REPORT UPSTREAM_REPORT

REFERENCE        reference/axioms_rev2_2026-12-09.log, the axiom report of revision 2 (an
                 unmodified copy of experiments/007/lean/logs/axioms_rev2_2026-12-09.log of
                 andebians/math-experiments, see the section "Provenance of the copied files" of
                 README.md; the Lean statements of revision 3 are those of revision 2).
DECODE_REPORT    the output of `lake env lean Decode/Audit.lean`.
UPSTREAM_REPORT  the output of `lake env lean DecodeUpstream/Audit.lean`.

Checks (all after replacing every run of white space by one space, since the pretty printer
breaks lines depending on the length of a name):

  1. For each of the 31 main statements NAME (tools/gen_audit.py, MAIN), the `#check` output for
     `Decode007.Upstream.NAME` in UPSTREAM_REPORT, with the name written `Decode007.NAME`, is
     identical to the `#check` output for `Decode007.NAME` in REFERENCE.  These statements carry
     the announced hypotheses and are proved in DecodeUpstream/Bridge.lean from the theorems of
     the library `Decode`.
  2. The definitions of the announced files printed in UPSTREAM_REPORT are identical to those
     printed in REFERENCE.
  3. Textual check of the renaming: in DECODE_REPORT, the `#check` output of the 31 main
     statements, the `#print` output of the 7 restated definitions (RENAME) and the `#print`
     output of the 4 definitions Decode007.Abc2, AbcPow, searchBound and searchBound4 (DECODE_DEFS,
     which are written with the restated tower and naturalRadical) become identical to those in
     REFERENCE once the restated names are replaced by the announced ones (Decode007.HypA by
     AbcInequalityRationals.Statement, Decode007.Hyp.tower by
     AbcInequalityRationals.AbcStatement.tower, and so on; see RENAME).  The proof that the
     restated definitions are the announced ones is DecodeUpstream/Bridge.lean, Part 1; this
     check only shows that nothing else changed in the printed statements.
  4. The two announced placeholders `statement` depend on `sorryAx` in REFERENCE and in
     UPSTREAM_REPORT (so the reports would show a dependence on `sorry`).

In all 31 + 7 + (31 + 7 + 4) + 2 * 2 = 84 comparisons.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_audit import MAIN  # noqa: E402

RENAME = [  # restated name (Decode/Hypotheses.lean) -> announced name
    ("Decode007.HypA", "AbcInequalityRationals.Statement"),
    ("Decode007.HypI", "FueterPolyaExplicit.Statement"),
    ("Decode007.Hyp.InjectiveFrom",
     "FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom"),
    ("Decode007.Hyp.AbcInequality", "AbcInequalityRationals.AbcStatement.AbcInequality"),
    ("Decode007.Hyp.NaturalInequalityAt",
     "AbcInequalityRationals.AbcStatement.NaturalInequalityAt"),
    ("Decode007.Hyp.naturalRadical", "AbcInequalityRationals.AbcStatement.naturalRadical"),
    ("Decode007.Hyp.tower", "AbcInequalityRationals.AbcStatement.tower"),
]
UPSTREAM_DEFS = [
    "AbcInequalityRationals.Statement", "AbcInequalityRationals.AbcStatement.AbcInequality",
    "AbcInequalityRationals.AbcStatement.NaturalInequalityAt",
    "AbcInequalityRationals.AbcStatement.naturalRadical",
    "AbcInequalityRationals.AbcStatement.tower", "FueterPolyaExplicit.Statement",
    "FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom",
]
DECODE_DEFS = ["Decode007.Abc2", "Decode007.AbcPow", "Decode007.searchBound",
               "Decode007.searchBound4"]
PLACEHOLDERS = ["AbcInequalityRationals.statement", "FueterPolyaExplicit.statement"]

START = re.compile(r"^(?:def (?P<def>\S+) : |(?P<ax>'.*' (?:depends on axioms|does not depend))"
                   r"|@?(?P<chk>Decode007(?:\.Upstream)?\.[A-Za-z0-9_']+) : )")


def blocks(path):
    """Map 'def NAME', 'axioms NAME' and 'check NAME' to the normalised text of the block."""
    out, key, cur = {}, None, []

    def flush():
        if key is not None:
            assert key not in out, "%s: %s printed twice" % (path, key)
            out[key] = " ".join(" ".join(cur).split())

    for line in open(path, encoding="utf-8").read().splitlines():
        m = START.match(line)
        if m:
            flush()
            if m.group("def"):
                key = "def " + m.group("def")
            elif m.group("chk"):
                key = "check " + m.group("chk")
            else:
                key = "axioms " + re.match(r"'(.*)' (?:depends|does not)", line).group(1)
            cur = [line]
        elif key is not None:
            cur.append(line)
    flush()
    return out


def rename(text):
    for old, new in RENAME:
        text = re.sub(re.escape(old) + r"(?![A-Za-z0-9_'])", new, text)
    return text


def main():
    ref, dec, up = (blocks(p) for p in sys.argv[1:4])
    bad, n = 0, 0

    def same(label, a, b):
        nonlocal bad, n
        n += 1
        if a is None or b is None or a != b:
            bad += 1
            print("DIFFERENT: %s\n  reference: %s\n  revision 4: %s" % (label, a, b))

    for name in MAIN:
        r = ref.get("check Decode007." + name)
        u = up.get("check Decode007.Upstream." + name)
        if u is not None:
            u = u.replace("Decode007.Upstream." + name, "Decode007." + name, 1)
        same("1. statement of %s (DecodeUpstream)" % name, r, u)
    for d in UPSTREAM_DEFS:
        same("2. definition %s" % d, ref.get("def " + d), up.get("def " + d))
    for name in MAIN:
        d = dec.get("check Decode007." + name)
        same("3. statement of %s (Decode, renamed)" % name, ref.get("check Decode007." + name),
             None if d is None else rename(d))
    for old, new in RENAME:
        d = dec.get("def " + old)
        same("3. definition %s (renamed to %s)" % (old, new), ref.get("def " + new),
             None if d is None else rename(d))
    for d in DECODE_DEFS:
        x = dec.get("def " + d)
        same("3. definition %s (renamed)" % d, ref.get("def " + d), None if x is None else rename(x))
    for p in PLACEHOLDERS:
        for label, rep in (("reference", ref), ("revision 4", up)):
            n += 1
            t = rep.get("axioms " + p, "")
            if "sorryAx" not in t:
                bad += 1
                print("4. %s: the axioms of %s do not show sorryAx: %r" % (label, p, t))
    print("comparison with revision 2: %d comparisons, %s" % (
        n, "all identical" if not bad else "%d difference(s)" % bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
