from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

source = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
compiler = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
if "version 4.33.1" not in compiler:
    raise ValueError(compiler)
names = ["HeptagonBareData", *[f"HeptagonBareGroup{i}" for i in range(6)], "HeptagonBareComplete"]
report = {"compiler": compiler, "source_commit": os.environ.get("GITHUB_SHA"), "modules": []}
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
for name in names:
    target = out / (name + ".lean")
    target.write_bytes((source / target.name).read_bytes())
    obj = out / (name + ".olean")
    cmd = ["lean", "-j1", "-M1024", "-o", obj.name, target.name]
    started = time.monotonic()
    run = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(name, run.stdout, flush=True)
    row = {"name": name, "source_sha256": digest(target), "command": cmd, "exit_code": run.returncode, "stdout": run.stdout, "elapsed_seconds": round(time.monotonic() - started, 3)}
    if obj.is_file():
        row["object_sha256"] = digest(obj)
    report["modules"].append(row)
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    if run.returncode:
        raise SystemExit(run.returncode)
    if name != names[0] and "does not depend on any axioms" not in run.stdout:
        raise ValueError("missing zero-axiom audit for " + name)
