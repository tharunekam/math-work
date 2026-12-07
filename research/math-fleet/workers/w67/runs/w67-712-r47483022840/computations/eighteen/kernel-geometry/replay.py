"""Recompile the registered eighteen-vertex geometry certificate with the pinned Lean release."""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
receipt = json.loads((root / "kernel-receipt.json").read_text())
lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert version == receipt["lean"], version
source = root / "src"
with tempfile.TemporaryDirectory() as temp:
    output = Path(temp)
    for row in receipt["modules"]:
        relative = Path(*row["module"].split(".")).with_suffix(".lean")
        path = source / relative
        assert hashlib.sha256(path.read_bytes()).hexdigest() == row["source_sha256"]
        target = (output / relative).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run([lean, "-j1", "-DElab.async=false", "--root=" + str(source),
                               "-o", str(target), str(path)], text=True, capture_output=True,
                              env={**os.environ, "LEAN_PATH": str(output)})
        assert (proc.returncode, proc.stdout, proc.stderr) == (0, row["stdout"], ""), (row["module"], proc)
        print(row["module"], flush=True)
