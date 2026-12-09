"""Strict Lean and native kernel replay for the repeated-41 forest lemmas."""
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
env = dict(os.environ, LEAN_PATH="." + (os.pathsep + os.environ["LEAN_PATH"] if os.environ.get("LEAN_PATH") else ""),
           MIMALLOC_EAGER_COMMIT="0")
endpoints = {
    "Repeated41ForestSplit": ["cancel", "full_intervals", "known_intervals"],
    "Repeated41ForestPartition": ["side_ordinary", "partition_cover"],
    "Repeated41ForestIntervals": ["weight_known", "from_forests"],
    "Repeated41ForestValuations": ["recover_widths"],
    "Repeated41ForestGroups": ["four_groups", "known_side_perm"],
    "Repeated41ForestGlobal": ["from_global"],
}
for module in sys.argv[1:] or list(endpoints):
    checks = []
    audit = "module\nprelude\nimport "+module+"\n"+"".join(
        f"#print axioms Repeated41ForestSplit.{name}\n" for name in endpoints[module])
    (ROOT / "Audit.lean").write_text(audit)
    for cmd in (["lean","-j1","-M580","-DElab.async=false","-DwarningAsError=true","-o",module+".olean",module+".lean"],
                ["leanchecker",module],["lean","-j1","-M540","-DElab.async=false","-DwarningAsError=true","Audit.lean"]):
        t = time.monotonic()
        r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        checks.append(dict(argv=cmd, exit=r.returncode, stdout=r.stdout, stderr=r.stderr, seconds=round(time.monotonic()-t,2)))
        if r.returncode:
            print(r.stdout,r.stderr,flush=True)
            sys.exit(r.returncode)
    for line in checks[-1]["stdout"].splitlines():
        if "does not depend on any axioms" in line: continue
        assert "depends on axioms: [" in line and line.endswith("]")
        assert set(line.split("[")[-1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}
    assert len(checks[-1]["stdout"].splitlines()) == len(endpoints[module])
    version = subprocess.check_output(["lean","--version"],env=env,text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    (ROOT / (module+".json")).write_text(json.dumps(dict(session="sess-20261208-2333-b855",lean=version,
        module=module,sha256=hashlib.sha256((ROOT/(module+".lean")).read_bytes()).hexdigest(),
        checks=checks,audit=audit),indent=2)+"\n")
    print(module, "accepted",flush=True)
