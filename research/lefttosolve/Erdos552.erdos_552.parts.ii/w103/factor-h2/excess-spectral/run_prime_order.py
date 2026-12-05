#!/usr/bin/env python3
"""Rebuild the 15 new modules in dependency order against W103's compiled prerequisites."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = Path(os.environ.get("LEAN", str(ROOT / "checker-runtime/lean/bin/lean")))
MODULES = (
    "PrimePivot", "PrimeInvolution", "PrimeResidue", "PrimeOrbit", "PrimeWords",
    "PrimeWalkTrace", "PrimeCirculantPower", "PrimePowerAlgebra", "PrimeSquareRigidity",
    "PrimeCyclicGraph", "PrimeLeaveRigidity", "PrimeCauchy", "PrimeRelationAutos",
    "PrimeTransitiveLeave", "PrimeOrderObstruction",
)
AUDIT = "prime-order-final-audit.lean"
paths = [HERE, HERE.parent / "quotient", HERE.parent / "host-deletion",
         HERE.parent / "order-construction", HERE.parent / "pentagons", ROOT / "next-factor"]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
version = subprocess.check_output([LEAN, "--version"], text=True).strip()
if "4.33.1" not in version:
    raise SystemExit(f"unexpected Lean version {version}")
# These are generated products of files named above. Rebuild them from their source.
for name in MODULES:
    (HERE / (name + ".olean")).unlink(missing_ok=True)
receipt = {"lean": version, "sources": {}, "status": "running"}
for name in (*MODULES, AUDIT):
    filename = name if name == AUDIT else name + ".lean"
    source = HERE / filename
    receipt["sources"][filename] = hashlib.sha256(source.read_bytes()).hexdigest()
    args = [str(LEAN), "-j1"]
    if name != AUDIT:
        args.extend(["-o", name + ".olean"])
    args.append(filename)
    print(f"checking {filename}", flush=True)
    result = subprocess.run(args, cwd=HERE, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    if result.returncode or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise SystemExit(f"failed checking {filename}, code {result.returncode}")
receipt["status"] = "passed"
print(json.dumps(receipt, sort_keys=True, indent=2), flush=True)
