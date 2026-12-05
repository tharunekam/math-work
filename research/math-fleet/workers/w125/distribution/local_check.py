"""Verify the reviewed digital arithmetic at the upstream Lean release."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

src = Path(sys.argv[1])
lean = sys.argv[2]
release = subprocess.check_output([lean, "--version"], text=True).strip()
assert "version 4.33.1," in release and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in release
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src.read_text()):
    raise ValueError("Unexpected declaration or proof escape")
command = [lean, "-j1", src.name]
proc = subprocess.run(command, cwd=src.parent, capture_output=True, text=True)
expected = {"quotient_digit","odd_square_div_eight","mixed_edges"}
lines = proc.stdout.splitlines()
assert proc.returncode == 0 and not proc.stderr, (proc.returncode, proc.stdout, proc.stderr)
found = set()
for row in lines:
    m = re.fullmatch(r"'A087597\.DigitalCancellation\.(\w+)' depends on axioms: \[(.*)\]",row)
    assert m and set(m[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, row
    found.add(m[1])
assert found == expected and len(lines)==len(found)
print(json.dumps({"command": ["lean","-j1",src.name], "compiler": release,
  "source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
  "exit":proc.returncode,"stdout":proc.stdout,"stderr":proc.stderr,
  "scope":"Three arithmetic lemmas used in the modular distribution argument."},indent=2))
