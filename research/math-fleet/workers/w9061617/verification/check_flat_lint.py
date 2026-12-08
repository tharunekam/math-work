"""Run the unchanged upstream static gate on both original single-file proofs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
source = root / "work/research/math-fleet/workers/w9061617/verification/single-file-original"
checkout, result = root / "canonical", root / "receipt"
result.mkdir(exist_ok=True)
inventory = json.loads((source / "source-receipt.json").read_text())
base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
if base != "bb9cc61e9485144c21a7be1d75b132ada04e6a4d":
    raise ValueError("Unexpected official checker snapshot")
report = {"canonical_commit": base, "worker": os.environ["GITHUB_SHA"], "results": {}}
failure = False
for local in sorted((source / "proofs").glob("*.lean")):
    relative = Path("proofs") / local.name
    candidate = checkout / relative
    candidate.parent.mkdir(exist_ok=True)
    data = local.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if not any(row["sha256"] == digest for row in inventory["candidates"].values()):
        raise ValueError("Unexpected committed physical Lean bytes")
    candidate.write_bytes(data)
    command = [sys.executable, "-I", "tools/lint.py", relative.as_posix(), "data/catalog.json"]
    run = subprocess.run(command, cwd=checkout, capture_output=True)
    (result / (local.stem + ".stdout")).write_bytes(run.stdout)
    (result / (local.stem + ".stderr")).write_bytes(run.stderr)
    verdict = json.loads(run.stdout)
    entry = {"sha256": digest, "bytes": len(data), "command": command, "exit": run.returncode,
             "verdict": verdict}
    report["results"][relative.as_posix()] = entry
    failure |= run.returncode != 1 or verdict["errors"] != ["file larger than 512 KiB"]
    print(json.dumps(entry), flush=True)
(result / "official-static-gate.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
if failure or len(report["results"]) != 2:
    raise SystemExit("The official gate reported an additional error or missing proof.")
