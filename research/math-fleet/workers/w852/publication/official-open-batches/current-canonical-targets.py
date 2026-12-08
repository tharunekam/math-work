"""Authenticate the current canonical files for all proposed targets by immutable Git identity."""
import json
import subprocess
import sys
from pathlib import Path

def git(*args):
    return subprocess.run(["git", *args], capture_output=True, check=True).stdout.decode().strip()

inventory = json.loads(Path(sys.argv[1]).read_text())
repository = "https://github.com/lefttosolve2/open-math-agents.git"
head = git("ls-remote", repository, "refs/heads/main").split()[0]
git("init", "--bare", "-q", "official.git")
git("-C", "official.git", "remote", "add", "origin", repository)
git("-C", "official.git", "fetch", "-q", "--no-tags", "--filter=blob:none", "--depth=1", "origin", head)
rows = []
for row in inventory["remaining_direct_children"]:
    target = row["id"]
    paths = [row["prerequisite_path"], row["proof_path"]] + [
        f"reductions/{target}.R{i}.lean" for i in (1,2,3)]
    files = {}
    for path in paths:
        line = git("-C", "official.git", "ls-tree", head, "--", path)
        if line:
            mode, kind, rest = line.split(None, 2)
            sha, filename = rest.split("\t", 1)
            assert filename == path and kind == "blob" and mode == "100644"
            files[path] = sha
    rows.append({"id": target, "canonical": files,
                 "expected_prerequisite": row["prerequisite_blob"],
                 "prerequisite_matched": files.get(row["prerequisite_path"]) == row["prerequisite_blob"]})
result = {"head": head, "rows": rows}
Path("receipts").mkdir(exist_ok=True)
Path("receipts/canonical-targets.json").write_text(json.dumps(result, indent=2)+"\n")
print("CURRENT_CANONICAL_FILES", json.dumps(result), flush=True)
