"""Check certificate soundness in the original kernel using only Std."""
from pathlib import Path
from hashlib import sha256
import os
import subprocess
import sys

source, lean, build = map(Path, sys.argv[1:])
build.mkdir(parents=True, exist_ok=True)
lean = lean.resolve()
version = subprocess.check_output([str(lean), "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
body = source.read_text(encoding="utf-8")
start = body.index("namespace OMA.")
stop = body.index("def rows000")
proof = (
    "import Std\nnoncomputable section\n" + body[start:stop] +
    "\n#print axioms accepted\n#print axioms family_of_check\n"
    "end FourTermInterval.Portable23\nend OMA.Erdos142P23\n"
)
path = build / "KernelFoundations.lean"
path.write_text(proof, encoding="utf-8", newline="\n")
output = subprocess.run(
    [str(lean), "-DwarningAsError=true", "-M1400", "-o", "KernelFoundations.olean", path.name],
    cwd=build, capture_output=True, encoding="utf-8", env={**os.environ, "LEAN_PATH": str(build.resolve())}
)
print(output.stdout, end="")
print(output.stderr, file=sys.stderr, end="")
output.check_returncode()
allowed = "[propext, Classical.choice, Quot.sound]"
assert output.stdout.count(allowed) == 2 and "sorryAx" not in output.stdout
print("Lean:", version)
print("Source SHA-256:", sha256(path.read_bytes()).hexdigest())
