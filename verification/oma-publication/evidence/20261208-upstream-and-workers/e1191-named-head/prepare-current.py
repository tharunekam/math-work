"""Stage the already authenticated two files in a fresh local canonical worktree."""
import json
from pathlib import Path
import shutil
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", "-C", "latest", *args], text=True).strip()


out = Path("results")
receipt = json.loads((out/"clean-fork.json").read_bytes())
assert git("rev-parse", "HEAD") == receipt["current_upstream"]
assert not git("status", "--porcelain")
for path, spec in receipt["sources"].items():
    target = Path("latest")/path
    original = Path("canonical")/path
    if target.exists() and target.read_bytes() != original.read_bytes():
        raise SystemExit("A different canonical source has already occupied " + path)
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(original,target)
    assert git("hash-object",path) == spec["blob"]
git("add","--sparse","--",*receipt["sources"])
delta = git("diff","--cached","--name-status").splitlines()
assert set(delta) <= {"A\t"+p for p in receipt["sources"]}
if delta:
    git("-c","user.name=Local proof checker","-c","user.email=checker@localhost","commit","--quiet","-m","Check the W96 and W9061606 proof pair against the current canonical checker")
assert not git("status","--porcelain")
(out/"canonical-overlay.json").write_text(json.dumps({"upstream_base":receipt["current_upstream"],
    "local_overlay":git("rev-parse","HEAD"),"added":delta,"two_source_blobs":receipt["sources"]},indent=2)+"\n")
# Remove only the locally generated reduction modules before rebuilding against the other official checker.
formal = Path("formal")
for directory in [formal/"OMAReductions",*(formal/".lake/build").glob("**/OMAReductions")]:
    if directory.is_dir(): shutil.rmtree(directory)
