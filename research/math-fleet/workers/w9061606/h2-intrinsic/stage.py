"""Reproduce the worker-only three-file candidate atop its canonical prerequisite tree."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

worker, out = map(Path, sys.argv[1:])
pins = json.loads((worker / "h2-intrinsic/receipt.json").read_text())
canonical = Path.cwd()
def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()
assert git("rev-parse", "HEAD") == pins["upstream"]
assert git("-C", os.environ["OMA_FC"], "rev-parse", "HEAD") == pins["formal_conjectures"]
assert git("-C", os.environ["OMA_FC"] + "/.lake/packages/mathlib", "rev-parse", "HEAD") == pins["mathlib"]
assert git("hash-object", "tools/lint.py") == pins["lint_blob"]
assert git("hash-object", "data/catalog.json") == pins["catalogue_blob"]
assert json.loads(Path("data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == pins["formal_conjectures"]
inputs = [(pins["prerequisite"], worker/"clean-fork/reduction.lean", pins["prerequisite_blob"])]
for f in pins["files"].values():
    inputs.append((f["path"], worker/"h2-intrinsic"/f["path"], f["blob"]))
for path, src, obj in inputs:
    data = src.read_bytes()
    target = canonical/path
    target.parent.mkdir(parents=True, exist_ok=True)
    view = subprocess.run(["git", "cat-file", "-e", "HEAD:" + path], capture_output=True)
    if view.returncode == 0:
        raise ValueError("The fixed verification base must predate "+path)
    target.write_bytes(data)
    assert git("hash-object", str(target)) == obj
    audit_source = out/path
    audit_source.parent.mkdir(parents=True, exist_ok=True)
    audit_source.write_bytes(data)
    git("add", "--sparse", "--", path)
assert set(git("diff","--cached","--name-only").splitlines()) == {row[0] for row in inputs}
git("-c", "user.name=Lean verification", "-c", "user.email=verification@localhost", "commit", "-qm",
    "Stage exact previously submitted parent and both intrinsic-band files for verification")
assert not git("status","--porcelain")
(out/"pins.json").write_text(json.dumps({
    "worker_commit":os.environ["GITHUB_SHA"], "canonical_base":pins["upstream"],
    "verification_commit":git("rev-parse","HEAD"), "verification_tree":git("rev-parse","HEAD^{tree}"),
    "formal":pins["formal_conjectures"], "mathlib":pins["mathlib"],
    "files":[{"path":p,"blob":b,"sha256":sha256(s.read_bytes()).hexdigest()} for p,s,b in inputs],
    "stock_checker_blob":git("hash-object","tools/check.sh"), "stock_lint_blob":pins["lint_blob"]
},indent=2)+"\n")
