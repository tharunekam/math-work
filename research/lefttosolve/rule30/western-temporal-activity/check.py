"""Replay the warning-strict Lean proof and its recorded axiom audits."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--full", action="store_true",
                    help="also generate and verify the singleton's 54,703-step witness")
args = parser.parse_args()
root = Path(__file__).resolve().parent
receipt = json.loads((root / "receipt.json").read_text())
modules = list(receipt["modules"])
if args.full:
    extra = json.loads((root / "late-receipt.json").read_text())
    if extra["toolchain_commit"] != receipt["toolchain_commit"]:
        raise SystemExit("Inconsistent compiler pins")
    modules.extend(extra["modules"])
lean = shutil.which("lean")
if lean is None:
    raise SystemExit("Lean 4.33.1 must be on PATH")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if receipt["toolchain_commit"] not in version:
    raise SystemExit(f"Unexpected compiler: {version}")

with tempfile.TemporaryDirectory() as work:
    cache = Path(work) / "objects"
    cache.mkdir()
    generated = Path(work) / "generated"
    if args.full:
        subprocess.run([sys.executable, "-I", root / "make-singleton-certificate.py", generated],
                       check=True)
        subprocess.run([sys.executable, "-I", root / "checker-pulse" / "make-gap-potentials.py",
                        generated], check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(cache), env.get("LEAN_PATH")]))
    for record in modules:
        name = record["name"]
        source = root / f"{name}.lean"
        generated_source = generated / f"{name}.lean"
        if not source.exists():
            source = generated_source
        if args.full and generated_source.exists() and generated_source.read_bytes() != source.read_bytes():
            raise SystemExit(f"Generated/stored source mismatch: {name}")
        if hashlib.sha256(source.read_bytes()).hexdigest() != record["source_sha256"]:
            raise SystemExit(f"Source hash mismatch: {name}")
        command = [lean, "-j1", "-M2400", "-DElab.async=false", "-DwarningAsError=true",
                   "-o", str(cache / f"{name}.olean"), source.name]
        check = subprocess.run(command, cwd=source.parent, env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
        if check.returncode or check.stdout != record["stdout"]:
            raise SystemExit(f"{name}: exit {check.returncode}\n{check.stdout}")
        print(f"{name}: {record['audits']} clean audits", flush=True)
