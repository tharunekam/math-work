"""Verify the four literal 350-square witnesses against the retained Lean toolchain."""
import hashlib
import json
import os
import subprocess
from datetime import datetime, timezone
from pathlib import Path

root = Path(__file__).resolve().parent
previous = json.loads((root / "four-cracked350-kernel.json").read_text())
source = root / "NativeFourCracked350.lean"
command = previous["command"]
environment = os.environ.copy()
environment.update(previous["environment"])
start = datetime.now(timezone.utc).isoformat()
with (root / "four-cracked350-corrected.log").open("w") as output:
    result = subprocess.run(command, cwd=root, env=environment,
                            stdout=output, stderr=subprocess.STDOUT, timeout=2700)
log = (root / "four-cracked350-corrected.log").read_text()
receipt = {
    "command": command,
    "environment": previous["environment"],
    "source": source.name,
    "sourceSHA256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "sourceBytes": source.stat().st_size,
    "start": start,
    "end": datetime.now(timezone.utc).isoformat(),
    "exit": result.returncode,
    "expectedAxiomRows": 12,
    "actualAxiomRows": log.count("depends on axioms:"),
    "output": log,
    "correction": "The canonical wd is k when upright=true. The renderer now derives that Boolean from width==label.",
}
(root / "four-cracked350-corrected.json").write_text(json.dumps(receipt, indent=2))
print(json.dumps({key:receipt[key] for key in ["exit","actualAxiomRows","sourceSHA256"]}), flush=True)
raise SystemExit(result.returncode)
