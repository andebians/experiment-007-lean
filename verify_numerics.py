#!/usr/bin/env python3
"""certXiv check, also run by verify.sh: the numerical tests of experiment 007.

    python3 verify_numerics.py

Runs the four test programs in code/ (unchanged copies of experiments/007/code of
andebians/math-experiments, see the section "Provenance of the copied files" of README.md), each
in this process with sys.argv = [program]
(so with its default parameters) and with its standard output captured.  A program passes if it
finishes without an exception (the programs check their claims with `assert`) and prints exactly
the output recorded in expected/ (unchanged copies of experiments/007/logs/*_output.txt).
Python standard library only; nothing is written, no network.  Exit status 0 iff all four pass.
"""
import sys

sys.dont_write_bytecode = True

import contextlib  # noqa: E402
import hashlib  # noqa: E402
import io  # noqa: E402
import os  # noqa: E402
import runpy  # noqa: E402
import time  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
PROGRAMS = ["check.py", "check_improved.py", "check_sharp.py", "check_uniqueness.py"]


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def run(program):
    path = os.path.join(HERE, "code", program)
    expected_path = os.path.join(HERE, "expected", program[:-3] + "_output.txt")
    with open(expected_path, encoding="utf-8") as f:
        expected = f.read()
    buf = io.StringIO()
    saved = sys.argv
    sys.argv = [path]
    t0 = time.perf_counter()
    error = None
    try:
        with contextlib.redirect_stdout(buf):
            runpy.run_path(path, run_name="__main__")
    except SystemExit as e:
        if e.code not in (None, 0):
            error = "exit status %r" % (e.code,)
    except BaseException as e:  # an AssertionError means a claim failed
        error = "%s: %s" % (type(e).__name__, e)
    finally:
        sys.argv = saved
    seconds = time.perf_counter() - t0
    out = buf.getvalue()
    print("code/%s (sha256 %s), %.1f s" % (program, sha256(path), seconds))
    if error is not None:
        print("  FAILED: %s" % error)
        return False
    if out != expected:
        print("  FAILED: the output differs from expected/%s_output.txt" % program[:-3])
        print("  --- output ---")
        print(out, end="" if out.endswith("\n") else "\n")
        return False
    print("  output identical to expected/%s_output.txt (%d lines)" % (
        program[:-3], len(out.splitlines())))
    return True


def main():
    print("Python %s" % sys.version.split()[0])
    results = [run(p) for p in PROGRAMS]
    ok = all(results)
    print("numerical checks: %s" % ("all %d passed" % len(results) if ok
                                    else "%d of %d failed" % (results.count(False), len(results))))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
