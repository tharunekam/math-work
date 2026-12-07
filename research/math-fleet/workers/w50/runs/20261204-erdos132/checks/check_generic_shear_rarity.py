"""Replay the exact canonical statement and each proof in a source-pinned manifest."""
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
manifest_file = sys.argv[1] if len(sys.argv) > 1 else "generic-shear-rarity-manifest.json"
manifest = json.loads((packet / "checks" / manifest_file).read_text(encoding="utf-8"))
results = root / "results"
results.mkdir(exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + env.get("LEAN_PATH", "")
records = []
canonical = manifest["canonical"]
formal_source = root / "upstream" / canonical["path"]
if subprocess.check_output(["git", "hash-object", formal_source], text=True).strip() != canonical["blob"]:
    raise ValueError("canonical declaration blob mismatch")
dest = Path(canonical["local_path"])
dest.parent.mkdir(exist_ok=True)
shutil.copyfile(formal_source, dest)
subprocess.run(["lean", "-j1", "-o", dest.with_suffix(".olean"), dest], env=env, check=True)
passed = set()
for row in manifest["modules"]:
    name = row["module"]
    checkout = root / row["checkout"]
    file = checkout / row["path"]
    blob = subprocess.check_output(["git", "hash-object", file], text=True).strip()
    if blob != row["blob"]:
        raise ValueError(f"{name}: expected {row['blob']}, read {blob}")
    blocked = [dep for dep in row["internal_prerequisites"] if dep not in passed]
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
