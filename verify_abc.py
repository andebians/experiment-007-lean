"""Check the exact abc input set for a clean certXiv checkout, then test maxform."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
src = root / "OAI"
expected = {}
for line in (root / "tools/oai_manifest.sha256").read_text().splitlines():
    digest, path = line.split()
    if path == "LICENSE" or path.startswith("lean/OAI/"):
        path = path.removeprefix("lean/OAI/")
        if path in expected:
            sys.exit(f"duplicate manifest entry: {path}")
        expected[path] = digest
if len(expected) != 570 or "NumberTheory/ABC/Effective/Main.lean" not in expected:
    sys.exit("incomplete effective abc manifest")
for path, digest in expected.items():
    f = src / path
    if not f.is_file() or sha256(f.read_bytes()).hexdigest() != digest:
        sys.exit(f"missing or changed: OAI/{path}")
extra = {f.relative_to(src).as_posix() for f in src.rglob("*.lean")} - expected.keys()
if extra:
    sys.exit(f"unexpected Lean inputs in replay checkout: {sorted(extra)}")
print("569 effective abc sources and licence match the pins", flush=True)
output = subprocess.check_output([sys.executable, "-B", "code/check_maxform.py"], cwd=root)
if output != (root / "expected/check_maxform_output.txt").read_bytes():
    sys.exit("maxform regression output differs")
print("maxform output matches the recorded result")
