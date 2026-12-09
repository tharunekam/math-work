"""Rebuild the clean two-file submission tree and run the unchanged upstream checker."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

packet = Path(__file__).resolve().parent
pins = json.loads((packet / "pins.json").read_bytes())
canonical = Path.cwd()
formal = Path(os.environ["OMA_FC"]).resolve()
out = Path(os.environ["RECEIPTS"]).resolve()
out.mkdir(exist_ok=True)

def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()

def save(name, obj):
    (out / name).write_text(json.dumps(obj, indent=2) + "\n")

assert git(canonical, "rev-parse", "HEAD") == pins["upstream"]
assert git(canonical, "rev-parse", "HEAD:" + pins["parent"]) == pins["parent_blob"]
assert git(canonical, "rev-parse", "HEAD:tools/check.sh") == pins["checker"]
assert git(canonical, "rev-parse", "HEAD:tools/lint.py") == pins["lint"]
assert git(formal, "rev-parse", "HEAD") == pins["formal"]
assert git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") == pins["mathlib"]
assert json.loads((canonical / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == pins["formal"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert pins["lean"] in version
for path, digests in pins["files"].items():
    src = (packet / path).read_bytes()
    assert hashlib.sha256(src).hexdigest() == digests["sha256"]
    target = canonical / path
    assert not target.exists()
    target.parent.mkdir(exist_ok=True)
    target.write_bytes(src)
    assert git(canonical, "hash-object", path) == digests["git_blob"]
    git(canonical, "add", "--sparse", "--", path)
assert set(git(canonical, "diff", "--cached", "--name-only").splitlines()) == set(pins["files"])
assert git(canonical, "write-tree") == pins["tree"]
git(canonical, "-c", "user.name=Erdos research swarm", "-c", "user.email=research@localhost", "commit", "-qm",
    "[problem-Erdos1191.erdos_1191.parts.i][sess-20261209-0449-3727] checkpoint: reproduce clean submission | remaining sorrys: 1")
assert not git(canonical, "status", "--porcelain")
report = {"base": pins["upstream"], "tree": pins["tree"], "verification_commit": git(canonical, "rev-parse", "HEAD"),
          "research_commit": os.environ["GITHUB_SHA"], "lean": version, "mathlib": pins["mathlib"],
          "formal": pins["formal"], "run_id": os.environ["GITHUB_RUN_ID"], "files": {}, "passed": False}
save("receipt.json", report)
parent = "OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1"
child = parent + "_H2_R1"
for path, binding in pins["files"].items():
    kind = path.split("/")[0]
    target, exported = (parent + ".H2", child + ".main") if kind == "reductions" else (child + ".H1", "OMA.solution")
    vpath = out / (kind + "-verdict.json")
    argv = ["bash", "tools/check.sh", path, str(vpath)]
    env = dict(os.environ, OMA_CHECK_GIT_SOURCE="1")
    with (out / (kind + ".stdout")).open("wb") as stdout, (out / (kind + ".stderr")).open("wb") as stderr:
        result = subprocess.run(argv, env=env, stdout=stdout, stderr=stderr)
    report["files"][path] = {**binding, "argv": argv, "exit": result.returncode, "stdout": kind + ".stdout",
                             "stderr": kind + ".stderr", "verdict": vpath.name, "accepted": False}
    save("receipt.json", report)
    result.check_returncode()
    v = json.loads(vpath.read_bytes())
    assert v["file"] == path and v["target"] == target and v["theorem"] == exported
    assert v["verdict"] == "accepted" and v["ok"] and not v["errors"], v
    audit = v["log"].split("OMA_AUDIT_")[-1]
    match = re.search("'"+ re.escape(exported) + r"' depends on axioms:\s*\[([^\]]*)\]",audit)
    if match:
        assert {x.strip() for x in match[1].split(",")} <= {"propext","Quot.sound","Classical.choice"}
    else:
        assert "'" + exported + "' does not depend on any axioms" in audit
    report["files"][path]["accepted"] = True
    save("receipt.json", report)
assert not git(canonical, "status", "--porcelain")
report["passed"] = True
save("receipt.json", report)
