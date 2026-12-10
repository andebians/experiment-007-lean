#!/usr/bin/env python3
"""Check the output of `lake build`.

    python3 tools/check_build_log.py LOG              (default target `Decode`)
    python3 tools/check_build_log.py --upstream LOG   (`lake build DecodeUpstream`)

The check fails if LOG does not contain Lake's line "Build completed successfully", if a line
contains "error", or if a line mentions `sorry` (this is the criterion of the certXiv replay:
Lean must not report a declaration that uses `sorry`).

With --upstream exactly four lines may mention `sorry`, all about the two announced placeholders
`AbcInequalityRationals.statement` and `FueterPolyaExplicit.statement` (each `:= sorry` in the
pinned mirror), which the library `DecodeUpstream` imports: Lean's two warnings
"declaration uses `sorry`" at Statements/AbcInequalityRationals.lean:49:8 and
Statements/FueterPolyaExplicit.lean:19:8, and the two lines of DecodeUpstream/Audit.lean that
print their axioms (with `sorryAx`).  No other line may mention `sorry`.
"""
import re
import sys

UPSTREAM_ALLOWED = [
    r"Statements/AbcInequalityRationals\.lean:49:8: declaration uses `sorry`",
    r"Statements/FueterPolyaExplicit\.lean:19:8: declaration uses `sorry`",
    r"'AbcInequalityRationals\.statement' depends on axioms: \[propext, sorryAx, Classical\.choice, Quot\.sound\]",
    r"'FueterPolyaExplicit\.statement' depends on axioms: \[propext, sorryAx, Classical\.choice, Quot\.sound\]",
]

args = sys.argv[1:]
upstream = args[:1] == ["--upstream"]
if upstream:
    args = args[1:]
(path,) = args
lines = open(path, encoding="utf-8").read().splitlines()
bad = 0
allowed_hits = 0
if not any("Build completed successfully" in ln for ln in lines):
    print("no line 'Build completed successfully'")
    bad += 1
for i, ln in enumerate(lines, 1):
    if "error" in ln.lower():
        print("line %d mentions an error: %s" % (i, ln))
        bad += 1
    if "sorry" in ln.lower():
        if upstream and any(re.search(p + r"\s*$", ln) for p in UPSTREAM_ALLOWED):
            allowed_hits += 1
        else:
            print("line %d mentions sorry: %s" % (i, ln))
            bad += 1
what = "lake build DecodeUpstream" if upstream else "lake build"
if bad:
    print("build log check (%s): %d problem(s)" % (what, bad))
    sys.exit(1)
if upstream:
    print("build log check (%s): build completed; the only lines that mention sorry are %d of "
          "the 4 expected lines about the two announced placeholders" % (what, allowed_hits))
else:
    print("build log check (%s): build completed; no line mentions sorry or an error" % what)
