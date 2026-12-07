"""Replay the warning-strict Lean proof and its declared axiom audits."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
receipt = json.loads((root / "receipt.json").read_text())
lean = shutil.which("lean")
if lean is None:
    raise SystemExit("Lean 4.33.1 must be on PATH")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if receipt["toolchain_commit"] not in version:
    raise SystemExit(f"Unexpected compiler: {version}")

with tempfile.TemporaryDirectory() as cache:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [cache, env.get("LEAN_PATH")]))
    for record in receipt["modules"]:
        name = record["name"]
        source = root / f"{name}.lean"
        if hashlib.sha256(source.read_bytes()).hexdigest() != record["source_sha256"]:
            raise SystemExit(f"Source hash mismatch: {source.name}")
        command = [lean, "-j1", "-M2400", "-DElab.async=false", "-DwarningAsError=true",
                   "-o", str(Path(cache) / f"{name}.olean"), source.name]
        check = subprocess.run(command, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
        if check.returncode or check.stdout != record["stdout"]:
            raise SystemExit(f"{name}: exit {check.returncode}\n{check.stdout}")
        print(f"{name}: {record['audits']} clean audits", flush=True)
