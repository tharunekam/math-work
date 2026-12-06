"""Compile the immutable neighboring proof and record its own raw verdict."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

source, result = map(Path, sys.argv[1:])
exports = {
    "EdgeMinimal": ["exists_tight_spanning", "independent_high_vertices"],
    "GeodesicTight": ["all_high_edges_on_each_geodesic"],
}
env = dict(os.environ)
env["LEAN_PATH"] = str(source) + os.pathsep + env.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
records = []
for module, names in exports.items():
    src, obj = source/(module+".lean"), source/(module+".olean")
    cmd = ["lean", "-j1", "--root="+str(source), "-o", str(obj), str(src)]
    start = time.monotonic()
    run = subprocess.run(cmd, env=env, capture_output=True)
    log = run.stdout + run.stderr
    (result/("W402-"+module+".log")).write_bytes(log)
    reports = {}
    for name in names:
        name = "W402.EdgeMinimal." + name
        matches = re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log.decode())
        if len(matches) == 1:
            reports[name] = sorted(filter(None, map(str.strip, matches[0].split(","))))
    accepted = run.returncode == 0 and obj.exists() and len(reports) == len(names) and all(set(x) <= {"propext", "Classical.choice", "Quot.sound"} for x in reports.values()) and "warning:" not in log.decode()
    record = dict(module=module,source_sha256=sha256(src.read_bytes()).hexdigest(),seconds=round(time.monotonic()-start,3),exit=run.returncode,command=cmd,lean=version,axioms=reports,accepted=accepted,stdout_sha256=sha256(log).hexdigest(),object_sha256=sha256(obj.read_bytes()).hexdigest() if obj.exists() else None)
    records.append(record)
    print(json.dumps(record),flush=True)
    (result/"W402-geodesic.json").write_text(json.dumps(records,indent=2)+"\n")
    if not accepted:
        raise SystemExit(1)
