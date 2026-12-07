"""Run the original native Lean checker on pinned guide proofs and physical examples."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

worker = Path(__file__).resolve().parents[2]
refs = json.loads((Path(__file__).parent / "inputs.json").read_text(encoding="utf-8"))
out = Path.cwd() / "result" / "kernel"
out.mkdir(parents=True, exist_ok=True)
binary = Path(os.environ["W402_LEAN_BIN"]) / ("lean.exe" if os.name == "nt" else "lean")
version = subprocess.run([str(binary), "--version"], capture_output=True, check=True)
(out / "version.stdout").write_bytes(version.stdout)
if refs["compiler"].encode() not in version.stdout or refs["compiler_commit"].encode() not in version.stdout:
    raise SystemExit("Compiler identity mismatch")

env = dict(os.environ, LEAN_PATH=str(out))
allowed = {"propext", "Classical.choice", "Quot.sound"}
results = []
failed = set()
for source in refs["modules"]:
    name = source["name"]
    path = worker / source["path"]
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != source["sha256"]:
        raise SystemExit(f"Input digest mismatch for {name}")
    imports = set(re.findall(rb"^import (\w+)$", raw, flags=re.M))
    blocked = sorted(failed.intersection(s.decode("utf-8") for s in imports))
    if blocked:
        failed.add(name)
        results.append({"module":name,"passed":False,"blocked_by":blocked,"exit":None})
        (out / "results.json").write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
        continue
    local = out / (name + ".lean")
    local.write_bytes(raw)
    obj = out / (name + ".olean")
    command = [str(binary), "-j1", "-DwarningAsError=true", "-o", obj.name, local.name]
    start = time.monotonic()
    try:
        run = subprocess.run(command, cwd=out, env=env, capture_output=True, timeout=480)
    except subprocess.TimeoutExpired as exc:
        run = subprocess.CompletedProcess(command,124,exc.stdout or b"",exc.stderr or b"")
    elapsed = time.monotonic() - start
    (out / (name + ".stdout")).write_bytes(run.stdout)
    (out / (name + ".stderr")).write_bytes(run.stderr)
    log = (run.stdout + run.stderr).decode("utf-8", errors="replace")
    reports = {}
    for target in source["reports"]:
        found = re.search("'" + re.escape(target) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
        if found:
            reports[target] = [x.strip() for x in (found.group(1) or "").split(",") if x.strip()]
    passed = (run.returncode == 0 and obj.is_file() and obj.stat().st_size > 56
              and set(reports) == set(source["reports"])
              and all(set(names) <= allowed for names in reports.values())
              and not re.search(r"(?mi)^.*(?:warning|error):", log))
    record = {"module":name, "source_sha256":source["sha256"], "command":command,
              "exit":run.returncode, "seconds":round(elapsed,3), "reports":reports, "passed":passed,
              "object_sha256":hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    results.append(record)
    (out / "results.json").write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
    print("W402_PREFIX_ORIGINAL",json.dumps(record),flush=True)
    if not passed:
        print(log, flush=True)
        failed.add(name)
if failed:
    sys.exit(1)
