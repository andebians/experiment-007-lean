#!/usr/bin/env python3
"""Test the three checkers of verify.sh on altered copies of the outputs of a run.

    python3 tools/test_checkers.py RUNDIR WORKDIR

RUNDIR holds build.txt, axioms_report.txt, build_upstream.txt and axioms_report_upstream.txt,
as written by verify.sh into logs/run/.  WORKDIR must not exist; the altered copies are written
there.  Each checker is run once on the unaltered file, where it must pass, and on altered
copies, where it must fail.  The script exits with status 0 only if every case behaves as
expected.  Run it from the top directory of the repository after a run of verify.sh.
"""
import os
import subprocess
import sys

MODS = ["Decode/Height.lean", "Decode/Sharp.lean", "Decode/SharpReal.lean",
        "Decode/Decoding.lean", "Decode/Tail.lean"]
REFERENCE = "reference/axioms_rev2_2026-12-09.log"


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: python3 tools/test_checkers.py RUNDIR WORKDIR")
    run, work = sys.argv[1], sys.argv[2]
    if os.path.exists(work):
        sys.exit("%s already exists" % work)
    os.makedirs(work)

    def read(name):
        with open(os.path.join(run, name), encoding="utf-8") as f:
            return f.read()

    def write(name, text):
        path = os.path.join(work, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        return path

    def altered(text, old, new):
        assert text.count(old) >= 1, old
        return text.replace(old, new, 1)

    def without_line(text, start):
        lines = text.splitlines(keepends=True)
        hits = [ln for ln in lines if ln.startswith(start)]
        assert len(hits) == 1, (start, len(hits))
        return "".join(ln for ln in lines if not ln.startswith(start))

    build = read("build.txt")
    build_up = read("build_upstream.txt")
    rep = read("axioms_report.txt")
    rep_up = read("axioms_report_upstream.txt")
    path = lambda name: os.path.join(run, name)

    check_build = ["python3", "tools/check_build_log.py"]
    check_ax = ["python3", "tools/check_axioms.py"]
    compare = ["python3", "tools/compare_rev3.py", REFERENCE]
    line_decode = "'Decode007.decode' depends on axioms: [propext, Classical.choice, Quot.sound]"
    line_decode_up = ("'Decode007.Upstream.decode' depends on axioms: "
                      "[propext, Classical.choice, Quot.sound]")
    stmt_up = "Decode007.Upstream.decode : AbcInequalityRationals.Statement →\n" \
              "  FueterPolyaExplicit.Statement →\n    ∀ {n : ℕ},\n      Odd n →"

    cases = [
        ("build log, unaltered", True, check_build + [path("build.txt")]),
        ("build log with a warning 'declaration uses sorry' appended", False,
         check_build + [write("build_sorry.txt", build +
                              "warning: Decode/Tail.lean:249:0: declaration uses `sorry`\n")]),
        ("build log with an error line appended", False,
         check_build + [write("build_error.txt", build +
                              "error: Decode/Tail.lean:1:0: unknown identifier 'x'\n")]),
        ("build log without the line 'Build completed successfully'", False,
         check_build + [write("build_incomplete.txt",
                              "".join(ln for ln in build.splitlines(keepends=True)
                                      if "Build completed successfully" not in ln))]),
        ("bridge build log, unaltered", True,
         check_build + ["--upstream", path("build_upstream.txt")]),
        ("bridge build log with a third 'declaration uses sorry' appended", False,
         check_build + ["--upstream", write("build_upstream_sorry.txt", build_up +
                        "warning: DecodeUpstream/Bridge.lean:20:8: declaration uses `sorry`\n")]),
        ("axiom report of Decode, unaltered", True,
         check_ax + ["Decode007", path("axioms_report.txt")] + MODS),
        ("axiom report of Decode with sorryAx inserted for decode", False,
         check_ax + ["Decode007", write("ax_sorry.txt", altered(
             rep, line_decode, line_decode.replace("propext,", "propext, sorryAx,")))] + MODS),
        ("axiom report of Decode with an axiom of the author's own for decode", False,
         check_ax + ["Decode007", write("ax_own.txt", altered(
             rep, line_decode, line_decode.replace("Quot.sound]", "Quot.sound, Decode007.ax]")))]
         + MODS),
        ("axiom report of Decode without the line of decode", False,
         check_ax + ["Decode007", write("ax_missing.txt", without_line(rep, "'Decode007.decode' "))]
         + MODS),
        ("axiom report of the bridge, unaltered", True,
         check_ax + ["Decode007.Upstream", path("axioms_report_upstream.txt"),
                     "DecodeUpstream/Bridge.lean"]),
        ("axiom report of the bridge with sorryAx inserted for decode", False,
         check_ax + ["Decode007.Upstream", write("ax_up_sorry.txt", altered(
             rep_up, line_decode_up, line_decode_up.replace("propext,", "propext, sorryAx,"))),
                     "DecodeUpstream/Bridge.lean"]),
        ("comparison with revision 2, unaltered", True,
         compare + [path("axioms_report.txt"), path("axioms_report_upstream.txt")]),
        ("comparison with revision 2, statement of decode in the bridge altered (Odd n -> Even n)",
         False,
         compare + [path("axioms_report.txt"), write("ax_up_stmt.txt", altered(
             rep_up, stmt_up, stmt_up.replace("Odd n", "Even n")))]),
        ("comparison with revision 2, statement of decode in Decode altered (Odd n -> Even n)",
         False,
         compare + [write("ax_stmt.txt", altered(
             rep, "Decode007.decode : Decode007.HypA →\n  Decode007.HypI →\n    ∀ {n : ℕ},\n"
                  "      Odd n →",
             "Decode007.decode : Decode007.HypA →\n  Decode007.HypI →\n    ∀ {n : ℕ},\n"
             "      Even n →")), path("axioms_report_upstream.txt")]),
    ]

    good = 0
    for label, should_pass, cmd in cases:
        r = subprocess.run(cmd, capture_output=True, text=True)
        out = (r.stdout + r.stderr).strip().splitlines()
        ok = (r.returncode == 0) == should_pass
        good += ok
        print("%s: exit status %d, expected %s: %s" % (
            label, r.returncode, "pass" if should_pass else "failure",
            "as expected" if ok else "NOT AS EXPECTED"))
        for ln in out[-3:]:
            print("    " + ln.replace(work, "WORKDIR").replace(run, "RUNDIR")[:200])
    print("== result: %d of %d cases as expected ==" % (good, len(cases)))
    sys.exit(0 if good == len(cases) else 1)


if __name__ == "__main__":
    main()
