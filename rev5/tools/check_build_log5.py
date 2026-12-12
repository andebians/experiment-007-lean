#!/usr/bin/env python3
"""Check the output of `lake build` for revision 5.

    python3 tools/check_build_log5.py LOG

As `../tools/check_build_log.py` (which the root package of revisions 2 to 4 uses and which is
not changed): the check fails if LOG does not contain Lake's line "Build completed successfully",
if a line contains "error", or if a line mentions `sorry`.  One kind of line is exempt: Lake's
line for a module that was built without any message, of the form

    ✔ [i/n] Built <module name> (<time>)

Such a line can contain "error" or "sorry" only in the module name.  OpenAI's library has a
module `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds`, which is
compiled with `OAI_FOUR=1`.  The exempt lines that contain one of the two words are counted and
printed.
"""
import re
import sys

CLEAN_BUILT = re.compile(r"^✔ \[\d+/\d+\] Built [A-Za-z0-9_.'«»]+(:[a-z.]+)?( \([0-9.]+m?s\))?\s*$")

(path,) = sys.argv[1:]
lines = open(path, encoding="utf-8").read().splitlines()
bad = 0
exempt = []
if not any("Build completed successfully" in ln for ln in lines):
    print("no line 'Build completed successfully'")
    bad += 1
for i, ln in enumerate(lines, 1):
    low = ln.lower()
    if "error" not in low and "sorry" not in low:
        continue
    if CLEAN_BUILT.match(ln):
        exempt.append((i, ln))
        continue
    if "error" in low:
        print("line %d mentions an error: %s" % (i, ln))
        bad += 1
    if "sorry" in low:
        print("line %d mentions sorry: %s" % (i, ln))
        bad += 1
for i, ln in exempt:
    print("line %d (a module built without messages; the word is in its name): %s" % (i, ln))
if bad:
    print("build log check (lake build): %d problem(s)" % bad)
    sys.exit(1)
print("build log check (lake build): build completed; no line mentions sorry or an error, "
      "apart from %d line(s) of modules built without messages whose names contain one of "
      "these words" % len(exempt))
