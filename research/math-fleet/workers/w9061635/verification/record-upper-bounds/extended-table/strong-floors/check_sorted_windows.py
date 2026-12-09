from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import sys
import time

root = Path.cwd()
formal = root / "formal"
results = root / "results"
source_dir = root / "worker/research/math-fleet/workers/w9061635/verification/record-upper-bounds/"
objects = formal / ".lake/build/lib/lean"
modules = [("PrimeWindows", "crt", []),
           ("SortedWindow", "extended-table/strong-floors", ["PrimeWindows"])]
# Validate the full lighter family first. Each higher-ratio instance has an
# exact independent measurement in complete-candidates.json and one Lean
# source; all have a common soundness proof.
for ratio in (2, 4):
    for k in range(25, 36):
        modules.append((f"SortedFloor{k}x{ratio}", "extended-table/strong-floors", ["SortedWindow"]))
objects.mkdir(parents=True, exist_ok=True)
results.mkdir(parents=True, exist_ok=True)
records = {}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def checkpoint():
    (results / "sorted-support-verdicts.json").write_text(
        json.dumps(records, indent=2)+"\n", encoding="utf-8"
    )
for name, folder, dependencies in modules:
    blocked = [dep for dep in dependencies if records[dep]["status"] != "passed"]
    if blocked:
        records[name] = {"status": "blocked", "dependencies": blocked}
        checkpoint()
        continue
    source = source_dir / folder / (name + ".lean")
    destination = formal / source.name
    shutil.copyfile(source, destination)
    obj = objects / (name + ".olean")
    command = [
        "lake", "env", "lean", "-j1", "-DElab.async=false", "-M6500",
        "-DwarningAsError=true", "-o", obj.relative_to(formal).as_posix(), destination.name,
    ]
    start = time.monotonic()
    result = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = results / (name + ".log")
    log.write_bytes(result.stdout)
    print(name, result.stdout.decode("utf-8", errors="replace"), flush=True)
    text = result.stdout.decode("utf-8", errors="replace")
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms", text)
    axioms = {axiom.strip() for group in reports for axiom in group.split(",") if axiom.strip()}
    expected = sum(line.startswith("#print axioms ") for line in source.read_text(encoding="utf-8").splitlines())
    passed = (
        result.returncode == 0 and obj.is_file() and len(reports) == expected and expected > 0
        and axioms <= {"propext", "Classical.choice", "Quot.sound"}
    )
    records[name] = {
        "status": "passed" if passed else "failed", "command": command,
        "axiom_reports": len(reports), "expected_reports": expected, "axioms": sorted(axioms),
        "seconds": round(time.monotonic()-start, 3), "exit": result.returncode,
        "source_sha256": digest(source), "stdout_sha256": digest(log),
        "object_sha256": digest(obj) if obj.is_file() else None,
    }
    checkpoint()
    print(name, records[name], flush=True)
if any(record["status"] != "passed" for record in records.values()):
    sys.exit(1)
