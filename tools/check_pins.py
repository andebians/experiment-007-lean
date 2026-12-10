#!/usr/bin/env python3
"""Check that the dependencies in .lake/packages are those pinned in lake-manifest.json, and that
the two announced statement files are unmodified at the pinned commit.

    python3 tools/check_pins.py

Prints, for each package of the manifest, its name and the commit checked out; for the two
statement files their SHA-256 and git blob id.  Exit status 1 if a package is missing, is at
another commit than the manifest pins, or if a statement file differs from the pinned commit.
"""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STATEMENTS = ["Statements/AbcInequalityRationals.lean", "Statements/FueterPolyaExplicit.lean"]


def git(path, *args):
    return subprocess.run(["git", "-C", path] + list(args), check=True, capture_output=True,
                          text=True).stdout.strip()


bad = 0
manifest = json.load(open(os.path.join(HERE, "lake-manifest.json"), encoding="utf-8"))
for p in manifest["packages"]:
    path = os.path.join(HERE, ".lake", "packages", p["name"])
    try:
        head = git(path, "rev-parse", "HEAD")
    except (OSError, subprocess.CalledProcessError):
        head = "MISSING"
    ok = head == p["rev"]
    bad += not ok
    print("%-20s %s %s" % (p["name"], head, "= manifest" if ok else "!= manifest " + p["rev"]))
stm = os.path.join(HERE, ".lake", "packages", "statements_12_07")
for f in STATEMENTS:
    data = open(os.path.join(stm, f), "rb").read()
    blob = git(stm, "rev-parse", "HEAD:" + f)
    clean = git(stm, "status", "--porcelain", "--", f) == ""
    bad += not clean
    print("%s sha256 %s blob %s %s" % (f, hashlib.sha256(data).hexdigest(), blob,
                                       "unmodified" if clean else "MODIFIED"))
print("pinned dependencies: %s" % ("all at the commits of lake-manifest.json, statement files "
                                   "unmodified" if not bad else "%d problem(s)" % bad))
sys.exit(1 if bad else 0)
