#!/usr/bin/env python3
"""Best-effort check that Python files parse with the grammar of an older Python version.

    python3 tools/check_py_syntax.py 3.12 FILE...

Parses each FILE with `ast.parse(..., feature_version=(3, 12))`.  Python's documentation calls this
option best-effort: it rejects most, not all, syntax that is newer than the given version.  The
script also lists the top-level modules that the files import (other than the files themselves),
so that their presence in the standard library of that version can be checked; it does not run
the files and does not test the library.  Exit status 1 if a file does not parse.
"""
import ast
import sys


def main():
    major, minor = (int(x) for x in sys.argv[1].split("."))
    files = sys.argv[2:]
    print("Python %s; grammar of Python %d.%d (ast.parse, feature_version)"
          % (sys.version.split()[0], major, minor))
    bad, mods = 0, set()
    for path in files:
        with open(path, encoding="utf-8") as f:
            src = f.read()
        try:
            tree = ast.parse(src, path, feature_version=(major, minor))
        except SyntaxError as e:
            bad += 1
            print("SYNTAX ERROR %s: %s" % (path, e))
            continue
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                mods.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                mods.add(node.module.split(".")[0])
        print("ok %s" % path)
    local = {p.rsplit("/", 1)[-1][:-3] for p in files if p.endswith(".py")}
    std = sorted(m for m in mods if m not in local)
    print("imported modules (other than the files above): %s" % " ".join(std))
    print("all in the standard library of this interpreter: %s"
          % all(m in sys.stdlib_module_names for m in std))
    print("%d file(s), %d with a syntax error" % (len(files), bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
