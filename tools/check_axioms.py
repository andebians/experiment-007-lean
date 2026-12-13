#!/usr/bin/env python3
"""Mechanical check of an axiom report.

    python3 tools/check_axioms.py NAMESPACE REPORT FILE...

REPORT is the output of `lake env lean Decode/Audit.lean` (NAMESPACE `Decode007`) or of
`lake env lean DecodeUpstream/Audit.lean` (NAMESPACE `Decode007.Upstream`).  The check succeeds
iff
  * every theorem declared at the start of a line of the FILEs has a line
    'NAMESPACE.NAME' depends on axioms: [...]   (or: does not depend on any axioms)
    in REPORT,
  * each such line shows a subset of {propext, Classical.choice, Quot.sound}, and
  * REPORT contains no error message.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ns, report_path, files = sys.argv[1], sys.argv[2], sys.argv[3:]
report = open(report_path, encoding="utf-8").read()
# `#print axioms` output may be wrapped over several lines: normalise white space first
flat = re.sub(r"\s+", " ", report)
pre = "'" + re.escape(ns) + r"\.([A-Za-z0-9_']+)' "
found = {}
for m in re.finditer(pre + r"depends on axioms: \[([^\]]*)\]", flat):
    found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
for m in re.finditer(pre + r"does not depend on any axioms", flat):
    found[m.group(1)] = set()
names = []
for path in files:
    for line in open(path, encoding="utf-8"):
        prefix = r"#print axioms " + re.escape(ns) + r"\." if ns.startswith("OAI.") else r"theorem\s+"
        m = re.match(prefix + r"([A-Za-z0-9_']+)", line)
        if m:
            names.append(m.group(1))
bad = 0
for n in names:
    if n not in found:
        print("MISSING in report: %s.%s" % (ns, n))
        bad += 1
    elif not found[n] <= ALLOWED:
        print("NON-STANDARD axioms for %s.%s: %s" % (ns, n, sorted(found[n] - ALLOWED)))
        bad += 1
if re.search(r"(^|\s)error:", report, re.I):
    print("the report contains an error message")
    bad += 1
if not names:
    print("no theorem found in the sources")
    bad += 1
print("axiom check (%s): %d theorem(s) in the sources, %d in the report, %s" % (
    ns, len(names), len(found), "all within [propext, Classical.choice, Quot.sound]" if not bad
    else "%d problem(s)" % bad))
sys.exit(1 if bad else 0)
