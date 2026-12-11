#!/usr/bin/env python3
"""Capture the exact source, compiler, type audit, and separate kernel replay."""
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
SOURCE = ROOT / "lemmas" / "DecreasingPairWeight7759.lean"
RUNTIME = Path(os.environ.get("PAIR_LEAN_RUNTIME", str(ROOT.parent / "lean-runtime" / "lean-4.33.1-linux")))
env = os.environ.copy()
env["PATH"] = str(RUNTIME / "bin") + os.pathsep + env.get("PATH", "")
env["LEAN_PATH"] = str(HERE)

def digest(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha256(data).hexdigest()}

receipt = {
    "session": "sess-20261211-2243-7759",
    "scope": "Finite decreasing-list pair identity and bound; no registered H2 assertion.",
    "source": {"path": str(SOURCE.relative_to(ROOT)), **digest(SOURCE)},
    "compiler": {"path": str(RUNTIME / "bin" / "lean"), **digest(RUNTIME / "bin" / "lean")},
    "kernel_checker": {"path": str(RUNTIME / "bin" / "leanchecker"), **digest(RUNTIME / "bin" / "leanchecker")},
    "environment": {"LEAN_PATH": str(HERE)},
    "commands": [],
}

def run(label, args, cwd):
    started = datetime.now(timezone.utc).isoformat()
    before = time.monotonic()
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True)
    elapsed = time.monotonic() - before
    streams = {}
    for name, data in (("stdout", result.stdout), ("stderr", result.stderr)):
        path = HERE / (label + "." + name + ".log")
        path.write_bytes(data)
        streams[name] = {"path": path.name, **digest(path)}
    receipt["commands"].append({"label": label, "argv": args, "cwd": str(cwd),
        "started_at": started, "finished_at": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": elapsed, "exit_code": result.returncode, **streams})
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{label}: exit {result.returncode}; {elapsed:.3f}s", flush=True)
    if result.returncode != 0:
        print(result.stdout.decode(errors="replace"), end="")
        print(result.stderr.decode(errors="replace"), end="")
        raise SystemExit(result.returncode)

strict = ["-j1", "-DElab.async=false", "-DwarningAsError=true"]
run("version", [str(RUNTIME / "bin" / "lean"), "--version"], HERE)
run("compile", [str(RUNTIME / "bin" / "lean"), *strict, "-o",
    str(HERE / "DecreasingPairWeight7759.olean"), SOURCE.name], SOURCE.parent)
run("audit", [str(RUNTIME / "bin" / "lean"), *strict, "Audit.lean"], HERE)
run("kernel", [str(RUNTIME / "bin" / "leanchecker"), "-v", "DecreasingPairWeight7759"], HERE)
assert digest(SOURCE) == {k: receipt["source"][k] for k in ("bytes", "sha256")}
receipt["object"] = {"path": "DecreasingPairWeight7759.olean", **digest(HERE / "DecreasingPairWeight7759.olean")}
receipt["audit_source"] = {"path": "Audit.lean", **digest(HERE / "Audit.lean")}
receipt["result"] = "STRICT_COMPILE_AND_INDEPENDENT_KERNEL_ACCEPTED"
(HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(receipt["result"], flush=True)
