#!/usr/bin/env python3
"""Create isolated Git commit objects for the exact standalone checker candidate."""
from pathlib import Path
import subprocess
import os
import hashlib
import json

root = Path(__file__).resolve().parent
repo = root.parent / "upstream"
out = root / "mo485909-submission"
base = "43f90123af851fab6e27c0ac3475d2caaae1dcb5"
task_env = os.environ.copy()
task_env["GIT_INDEX_FILE"] = str(root.parent / "private/mo485909-candidate.index")
task_env["GIT_AUTHOR_NAME"] = "Codex"
task_env["GIT_AUTHOR_EMAIL"] = "codex@openai.com"
task_env["GIT_COMMITTER_NAME"] = "Codex"
task_env["GIT_COMMITTER_EMAIL"] = "codex@openai.com"

def git(*args, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data, env=task_env)

assert not git("ls-tree", "--name-only", base, "--", "statements/mo-485909.lean", "proofs/mo-485909.lean")
manifest = {
    "target": "mo-485909",
    "base": base,
    "tools_tree": git("rev-parse", base + ":tools").decode().strip(),
    "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean": "4.33.1",
    "checker_sha256": hashlib.sha256(git("show", base + ":tools/check.sh")).hexdigest(),
    "lint_sha256": hashlib.sha256(git("show", base + ":tools/lint.py")).hexdigest(),
    "kernel_run": "https://github.com/tharunekam/math-work/actions/runs/47133018297",
    "kernel_source_commit": "74b6c6405ddb73980e84b61cd8ad8b17c3fc5805",
    "kernel_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "scope": "Full p=2 counterexample with concrete von Neumann and faithful normal semifinite trace certificate",
    "verification_status": "Integrated kernel theorem checked; assembled official checks pending",
}
git("read-tree", base)
parent = base
for kind in ["statement", "proof"]:
    data = (root / ("mo-485909-" + kind + ".lean")).read_bytes()
    rel = kind + "s/mo-485909.lean"
    blob = git("hash-object", "-w", "--stdin", data=data).decode().strip()
    git("update-index", "--add", "--cacheinfo", "100644," + blob + "," + rel)
    tree = git("write-tree", "--missing-ok").decode().strip()
    msg = ("Private checker candidate: complete MO485909 " + kind + "\n").encode()
    commit = git("commit-tree", tree, "-p", parent, data=msg).decode().strip()
    raw_commit = git("cat-file", "commit", commit)
    (out / rel).parent.mkdir(parents=True, exist_ok=True)
    (out / rel).write_bytes(data)
    (out / "git").mkdir(exist_ok=True)
    (out / "git" / (kind + ".commit")).write_bytes(raw_commit)
    manifest[kind + "_head"] = commit
    manifest[kind + "_tree"] = tree
    manifest[kind + "_sha256"] = hashlib.sha256(data).hexdigest()
    parent = commit
manifest["changed_paths"] = git("diff-tree", "--no-commit-id", "--name-only", "-r", base, parent).decode().splitlines()
assert manifest["changed_paths"] == ["proofs/mo-485909.lean", "statements/mo-485909.lean"]
assert not git("diff", "--name-only", base, parent, "--", "tools/", "data/")
(out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps(manifest, indent=2))
