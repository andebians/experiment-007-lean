#!/usr/bin/env python3
"""certXiv check, also run by verify.sh: the generated Lean files are up to date.

    python3 verify_generated.py

Decode/Audit.lean (tools/gen_audit.py) prints the axioms of every theorem of the library `Decode`;
DecodeUpstream/Bridge.lean.txt and DecodeUpstream/Audit.lean.txt (tools/gen_bridge.py) restate every such
theorem with the announced hypotheses and print their axioms.  This script runs both generators on
the five proof files, in this process, and compares their output with the files in the
repository.  Python standard library only; nothing is written.  Exit status 0 iff all four
files are identical to the output of the generators.
"""
import sys

sys.dont_write_bytecode = True

import contextlib  # noqa: E402
import io  # noqa: E402
import os  # noqa: E402
import runpy  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
MODS = ["Decode/Height.lean", "Decode/Sharp.lean", "Decode/SharpReal.lean",
        "Decode/Decoding.lean", "Decode/Tail.lean"]
CASES = [("Audit5.lean", "tools/gen_audit5.py", []),
         ("Decode/Audit.lean", "tools/gen_audit.py", []),
         ("DecodeUpstream/Bridge.lean.txt", "tools/gen_bridge.py", ["bridge"]),
         ("DecodeUpstream/Audit.lean.txt", "tools/gen_bridge.py", ["audit"])]


def generate(script, args):
    buf = io.StringIO()
    saved, cwd = sys.argv, os.getcwd()
    sys.argv = [script] + args + ([] if script.endswith("gen_audit5.py") else MODS)
    os.chdir(HERE)
    try:
        with contextlib.redirect_stdout(buf):
            runpy.run_path(os.path.join(HERE, script), run_name="__main__")
    finally:
        sys.argv = saved
        os.chdir(cwd)
    return buf.getvalue()


def main():
    bad = 0
    for target, script, args in CASES:
        with open(os.path.join(HERE, target), encoding="utf-8") as f:
            current = f.read()
        if generate(script, args) == current:
            print("%s is identical to the output of %s" % (target, " ".join([script] + args)))
        else:
            print("%s is NOT the output of %s" % (target, " ".join([script] + args)))
            bad += 1
    print("generated files: %s" % ("all up to date" if not bad else "%d out of date" % bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
