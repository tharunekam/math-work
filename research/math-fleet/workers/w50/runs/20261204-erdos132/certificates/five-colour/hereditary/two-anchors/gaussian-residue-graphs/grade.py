import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
output = Path(sys.argv[1]).resolve()
os.chdir(output)
env = dict(os.environ, LEAN_PATH=str(output))
tables = json.loads(Path("manifest.json").read_text())
rows = []
core = {"module":"GaussianGrid", "rows":0}
for record in [core, *tables]:
    name = record["module"]
    src = Path(name + ".lean")
    obj = Path(name + ".olean")
    cmd = ["lean", "-j1", "-o", str(obj), str(src)]
    run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(run.stdout, end="", flush=True)
    Path(name + ".log").write_text(run.stdout)
    if run.returncode or "sorryAx" in run.stdout or "warning:" in run.stdout:
        raise RuntimeError(f"{name} failed: {run.returncode}")
    names = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",run.stdout)
    expected = {f"Erdos132.GaussianGrid.Order{record.get('p')}.passed{i}" for i in range(record["rows"])}
    if set(names) != expected or len(names) != len(expected):
        raise RuntimeError(f"{name}: expected {len(expected)} declarations, got {len(names)}")
    for listed in re.findall(r"depends on axioms:\s*\[([^]]*)\]",run.stdout):
        if set(t.strip() for t in listed.split(",") if t.strip()) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"{name}: {listed}")
    digest=lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    rows.append(dict(module=name,command=cmd,source_sha256=digest(src),object_sha256=digest(obj),axiom_reports=len(expected),exit_status=run.returncode))
    Path("kernel.json").write_text(json.dumps(dict(head=os.environ["GITHUB_SHA"],lean=subprocess.check_output(["lean","--version"],text=True).strip(),results=rows),indent=2)+"\n")
