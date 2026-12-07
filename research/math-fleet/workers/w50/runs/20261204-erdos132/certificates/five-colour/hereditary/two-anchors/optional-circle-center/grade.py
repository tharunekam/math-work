"""Check exact W50 dependencies and the published optional-center proof and its cardinality specialization."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
manifest = json.loads((here / "modules.json").read_text(encoding="utf8"))
repos = {key: Path(os.environ["GITHUB_WORKSPACE"], key) for key in ("paper", "research", "official")}
target = Path(sys.argv[1]).resolve()
target.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = str(target) + os.pathsep + env.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], text=True, env=env).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise RuntimeError("unexpected Lean " + version)
receipt = {"revision": env["GITHUB_SHA"], "version": version, "research": manifest["research_revision"], "modules": []}
def record():
    (target / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
for mod in manifest["modules"]:
    src = (repos[mod["repository"]] / mod["file"]).read_bytes()
    if hashlib.sha256(src).hexdigest() != mod["sha256"]:
        raise RuntimeError("source hash mismatch for " + mod["name"])
    name = mod["name"].replace(".", "/")
    dest = target / (name + ".lean")
    dest.parent.mkdir(exist_ok=True, parents=True)
    dest.write_bytes(src)
    cmd = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
    proc = subprocess.run(cmd, cwd=target, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = proc.stdout.decode("utf8")
    print(mod["name"], log, flush=True)
    receipt["modules"].append({"name": mod["name"], "sha256": mod["sha256"], "command": cmd, "exit_code": proc.returncode, "stdout": log})
    record()
    if proc.returncode:
        raise SystemExit(proc.returncode)
    if mod["role"] == "new":
        expected = re.findall(r"^#print axioms ([\w.]+)", src.decode("utf8"), re.M)
        reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
        if set(expected) != {n for n, _ in reports} or len(expected) != len(reports):
            raise RuntimeError("missing axiom verdict in " + mod["name"])
        for n, ax in reports:
            if ax and set(x.strip() for x in ax.split(",")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("unapproved axiom in " + n + ": " + ax)
        if "warning:" in log or "error:" in log:
            raise RuntimeError("unexpected diagnostics in " + mod["name"])
receipt["complete"] = True
record()
