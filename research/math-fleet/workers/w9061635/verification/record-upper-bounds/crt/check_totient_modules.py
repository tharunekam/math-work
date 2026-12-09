from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import time

root = Path.cwd()
formal = root / "formal"
results = root / "results"
objects = formal / ".lake/build/lib/lean"
source_dir = root / "worker/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/"
modules = {
    "PrimeCuts": [],
    "LocalCyclicRank": [],
    "ThreeSpacing": [],
    "OrderedSteps": ["PrimeCuts"],
    "LocalCyclicBuckets": ["LocalCyclicRank"],
    "FixedPrimeSupport": ["OrderedSteps"],
    "TwoThreeSupport": ["OrderedSteps", "ThreeSpacing"],
    "LocalTotientSupport": ["FixedPrimeSupport", "LocalCyclicBuckets"],
}
objects.mkdir(parents=True, exist_ok=True)
rows = {}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def store():
    (results / "totient-module-verdicts.json").write_text(json.dumps(rows, indent=2)+"\n", encoding="utf-8")
for name, dependencies in modules.items():
    blocked = [dep for dep in dependencies if rows[dep]["status"] != "passed"]
    if blocked:
        rows[name] = {"status": "blocked", "dependencies": blocked}
        store()
        continue
    source = source_dir / (name+".lean")
    target = formal / source.name
    shutil.copyfile(source, target)
    obj = objects / (name+".olean")
    command = ["lake","env","lean","-j1","-DElab.async=false","-M6500",
               "-DwarningAsError=true","-o",obj.relative_to(formal).as_posix(),target.name]
    start = time.monotonic()
    run = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = results / (name+".log")
    log.write_bytes(run.stdout)
    print(name, run.stdout.decode("utf-8", errors="replace"), flush=True)
    okay = (run.returncode==0 and obj.is_file() and b"sorryAx" not in run.stdout and b"Lean.ofReduceBool" not in run.stdout)
    rows[name] = dict(status="passed" if okay else "failed", seconds=round(time.monotonic()-start,3),
                      command=command, source_sha256=digest(source), stdout_sha256=digest(log),
                      exit=run.returncode, object_sha256=digest(obj) if obj.is_file() else None)
    store()
if any(row["status"]!="passed" for row in rows.values()):
    sys.exit(1)
