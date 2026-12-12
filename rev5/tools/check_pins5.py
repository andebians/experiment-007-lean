#!/usr/bin/env python3
"""Check the pins of the subproject rev5/.

    python3 tools/check_pins5.py

* every package of rev5/lake-manifest.json is checked out in rev5/.lake/packages at the pinned
  commit;
* every file listed in tools/oai_manifest.sha256 (and, if the environment variable OAI_FOUR is 1,
  in tools/oai_four_manifest.sha256) is present under oai/ (prefix lean/ removed) with the SHA-256
  sum of the manifest, and oai/ contains no other Lean file;
* the six proof files of revision 4 that the library `Decode` compiles from the parent directory
  are listed with their SHA-256 sums (they are not changed by revision 5).
Exit status 1 on any problem.
"""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REV4 = ["Decode/Hypotheses.lean", "Decode/Height.lean", "Decode/Sharp.lean",
        "Decode/SharpReal.lean", "Decode/Decoding.lean", "Decode/Tail.lean"]


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def main():
    bad = 0
    manifest = json.load(open(os.path.join(HERE, "lake-manifest.json"), encoding="utf-8"))
    for p in manifest["packages"]:
        path = os.path.join(HERE, ".lake", "packages", p["name"])
        try:
            head = subprocess.run(["git", "-C", path, "rev-parse", "HEAD"], check=True,
                                  capture_output=True, text=True).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            head = "MISSING"
        ok = head == p["rev"]
        bad += not ok
        print("%-20s %s %s" % (p["name"], head, "= manifest" if ok else "!= manifest " + p["rev"]))
    listed = set()
    nbad = 0
    names = ["oai_manifest.sha256"]
    if os.environ.get("OAI_FOUR") == "1":
        names.append("oai_four_manifest.sha256")
    lines = []
    for name in names:
        lines += open(os.path.join(HERE, "tools", name), encoding="utf-8").read().splitlines()
    for line in lines:
        digest, rel = line.split()
        local = rel[len("lean/"):] if rel.startswith("lean/") else rel
        listed.add(local)
        path = os.path.join(HERE, "oai", local)
        if not os.path.exists(path) or sha(path) != digest:
            print("oai/%s: missing or different from the manifest" % local)
            nbad += 1
    extra = []
    for root, _, files in os.walk(os.path.join(HERE, "oai")):
        for f in files:
            rel = os.path.relpath(os.path.join(root, f), os.path.join(HERE, "oai"))
            if f.endswith(".lean") and rel not in listed:
                extra.append(rel)
    for e in extra:
        print("oai/%s: not in the manifest" % e)
    bad += nbad + len(extra)
    print("openai/math files: %d listed, %s" % (len(listed), "all present with the pinned sums"
                                              if not nbad and not extra else "problems"))
    for f in REV4:
        print("%s sha256 %s" % (f, sha(os.path.join(HERE, "..", f))))
    print("pins of rev5: %s" % ("ok" if not bad else "%d problem(s)" % bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
