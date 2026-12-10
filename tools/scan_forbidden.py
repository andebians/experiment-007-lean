#!/usr/bin/env python3
"""Scan Lean sources for constructs that would weaken a proof.

Comments (nested /- -/ blocks, -- lines) and string literals are stripped first, so that prose such
as "stated there with `sorry`" does not trigger.  Exit status 1 if a forbidden token is found.
The list is a first filter, not a complete one: it contains several commands that define or run
metaprograms (`elab`, `macro`, `syntax`, `run_cmd`, `initialize`, ...), but not all of them
(`run_meta`, `run_elab` and `#eval` are not on it).  The authoritative checks remain the build
output, `#print axioms` (Decode/Audit.lean) and the kernel replay; tools/test_verify_cases.sh adds
declarations with `run_meta` and shows that these checks catch them.
"""
import re
import sys

FORBIDDEN = ["sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by", "extern",
             "opaque", "ofReduceBool", "reduceBool", "elab", "elab_rules", "macro", "macro_rules",
             "syntax", "run_cmd", "initialize", "csimp", "debug.skipKernelTC", "partial"]


def strip(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


bad = 0
for path in sys.argv[1:]:
    code = strip(open(path, encoding="utf-8").read())
    for ln, line in enumerate(code.split("\n"), 1):
        for tok in FORBIDDEN:
            if re.search(r"(?<![A-Za-z0-9_.])" + re.escape(tok) + r"(?![A-Za-z0-9_])", line):
                print("%s:%d: forbidden token `%s`: %s" % (path, ln, tok, line.strip()))
                bad += 1
print("scanned %d file(s): %s" % (len(sys.argv) - 1, "no forbidden constructs" if not bad
                                   else "%d hit(s)" % bad))
sys.exit(1 if bad else 0)
