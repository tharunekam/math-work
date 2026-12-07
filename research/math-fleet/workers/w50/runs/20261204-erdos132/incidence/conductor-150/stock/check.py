import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

manifest = json.loads(Path(__file__).with_name("manifest.json").read_text(encoding="utf-8"))
workspace = Path(os.environ["GITHUB_WORKSPACE"])
env = os.environ.copy()
env["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + env.get("LEAN_PATH", "")
permitted = {"propext", "Classical.choice", "Quot.sound"}
failed = set()
audited = set()
lane = int(os.environ["CENSUS_LANE"])
for module in manifest["modules"]:
    if module["lane"] not in {-1, lane}:
        continue
    name = module["name"]
    checkout = workspace / module["checkout"]
    source = checkout / module["path"]
    content = source.read_bytes()
    blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
    if blob != module["blob"]:
        raise ValueError(f"{name}: source {blob} differs from manifest {module['blob']}")
    print("SOURCE", name, blob, hashlib.sha256(content).hexdigest(), flush=True)
    if blockers := failed.intersection(module["imports"]):
        print("BLOCKED", name, sorted(blockers), flush=True)
        failed.add(name)
        continue
    rel = Path(*name.split("."))
    target = rel.with_suffix(".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    cmd = ["lean.exe", "-j1", "-o", str(rel.with_suffix(".olean")), str(target)]
    print("COMMAND", *cmd, flush=True)
    proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(proc.stdout)
    sys.stdout.flush()
    print("EXIT", name, proc.returncode, flush=True)
    output = proc.stdout.decode("utf-8", errors="replace")
    assumptions = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S)
    for theorem, names in assumptions:
        used = {part.strip() for part in names.split(",") if part.strip()}
        if used - permitted:
            print("UNAPPROVED", theorem, sorted(used - permitted), flush=True)
            failed.add(name)
        else:
            audited.add(theorem)
    audited.update(re.findall(r"'([^']+)' does not depend on any axioms", output))
    if proc.returncode or "sorryAx" in output:
        failed.add(name)
missing = {t["name"] for t in manifest["targets"] if t["lane"] in {-1, lane}} - audited
print("UNAUDITED_TARGETS", sorted(missing), flush=True)
print("FAILED_OR_BLOCKED", sorted(failed), flush=True)
sys.exit(bool(failed or missing))
