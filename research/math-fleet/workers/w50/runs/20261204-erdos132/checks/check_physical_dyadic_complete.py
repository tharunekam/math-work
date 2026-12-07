"""Connect the independently source-pinned, kernel-built finite certificate lanes to the original canonical physical theorem."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
root = Path(os.environ["GITHUB_WORKSPACE"])
packet = root / "evidence" / "research/math-fleet/workers/w50/runs/20261204-erdos132"
manifest = json.loads((packet / "checks/physical-dyadic-complete-manifest.json").read_text(encoding="utf-8"))
results = root / "results"
results.mkdir(exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + env.get("LEAN_PATH", "")
records = []
passed = set()
external = set()
for item in manifest["prerequisite_shards"]:
    name = item["module"]
    source = root / "evidence" / "research/math-fleet/workers/w50/runs/20261204-erdos132/finite/physical-residue" / (name + ".lean")
    assert subprocess.check_output(["git", "hash-object", source], text=True).strip() == item["source_blob"]
    grade = json.loads(Path(f"lane-{item['lane']}-checks.json").read_text(encoding="utf-8"))
    row = next(r for r in grade if r["module"] == name)
    assert row["blob"] == item["source_blob"] and row["exit"] == row["audit_exit"] == 0
    assert Path(name + ".olean").is_file()
    external.add(name)
print(f"Imported {len(external)} individually kernel-checked finite modules", flush=True)
for row in manifest["modules"]:
    name = row["module"]
    checkout = root / row["checkout"]
    file = checkout / row["path"]
    blob = subprocess.check_output(["git", "hash-object", file], text=True).strip()
    if blob != row["blob"]:
        raise ValueError(f"{name}: expected {row['blob']}, read {blob}")
    blocked = [dep for dep in row["internal_prerequisites"] if dep not in passed and dep not in external]
    if blocked:
        records.append({"module": name, "blocked_by": blocked})
        print(f"Blocked {name} on {', '.join(blocked)}", flush=True)
        continue
    dest = Path(name + ".lean")
    shutil.copyfile(file, dest)
    digest = hashlib.sha256(dest.read_bytes()).hexdigest()
    print("::group::" + name, flush=True)
    print(digest + "  " + dest.name, flush=True)
    cmd = ["lean", "-j1", "-o", name + ".olean", str(dest)]
    print("+ " + " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = results / (name + ".log")
    log.write_bytes(proc.stdout)
    print(proc.stdout.decode("utf-8", errors="replace"), flush=True)
    print("Lean exit " + str(proc.returncode), flush=True)
    audit = subprocess.run([sys.executable, str(packet / "checks/audit_lean_log.py"), str(dest), str(log)], env=env)
    print("::endgroup::", flush=True)
    records.append({"module": name, "path": row["path"], "blob": blob,
                    "sha256": digest, "command": cmd, "exit": proc.returncode, "audit_exit": audit.returncode})
    if proc.returncode == 0 and audit.returncode == 0:
        passed.add(name)
(results / "module-checks.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
sys.exit(0 if len(passed) == len(manifest["modules"]) else 1)
