"""Replay the whole authenticated Rule 30 module closure with Lean 4.33.1."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
receipt = json.loads((here / "receipt.json").read_text())
lean = shutil.which("lean")
if lean is None:
    raise SystemExit("The pinned Lean compiler must be on PATH")
version = subprocess.check_output([lean, "--version"], text=True)
if receipt["compiler_commit"] not in version:
    raise SystemExit(f"Unexpected Lean compiler {version.strip()}")

with tempfile.TemporaryDirectory() as stage:
    objects = Path(stage) / "objects"
    objects.mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(objects), env.get("LEAN_PATH")]))
    for row in receipt["modules"]:
        source = here.parent / row["path"]
        if hashlib.sha256(source.read_bytes()).hexdigest() != row["source_sha256"]:
            raise SystemExit(f"Source digest mismatch for {row['name']}")
        argv = [lean, "-j1", "-M550", "-DElab.async=false", "-DwarningAsError=true",
                "-o", str(objects / (row["name"] + ".olean")), source.name]
        done = subprocess.run(argv, cwd=source.parent, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
        if done.returncode != 0 or done.stdout != row["stdout"]:
            raise SystemExit(f"{row['name']} exited {done.returncode}\n{done.stdout}")
        print(f"{row['name']} passed {row['audits']} axiom audits", flush=True)
