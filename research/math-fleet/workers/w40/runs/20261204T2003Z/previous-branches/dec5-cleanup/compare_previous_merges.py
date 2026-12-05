"""Compare the user's original submission, upstream merge and current main by Git object identity."""
import json
from pathlib import Path
import subprocess
import tempfile

rows = json.loads(Path(__file__).with_name("new-merged-input.json").read_text())

def git(cwd, *arguments):
    return subprocess.check_output(["git", "-C", str(cwd), *arguments], text=True).strip()

def fetch(cwd, repo, specs):
    git(cwd, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "https://github.com/" + repo + ".git", *specs)

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    git(root, "init", "-q")
    fetch(root, "lefttosolve2/open-math-agents", ["refs/heads/main:refs/audit/main"] + [row["merge_commit"] + ":refs/audit/merge/" + str(row["pr"]) for row in rows])
    fetch(root, "tharunekam/open-math-agents", [row["head"] + ":refs/audit/head/" + str(row["pr"]) for row in rows])
    main = git(root, "rev-parse", "refs/audit/main")
    for row in rows:
        row["status"] = "MERGED"
        row["submitted_blob"] = git(root, "rev-parse", row["head"] + ":" + row["path"])
        row["merge_blob"] = git(root, "rev-parse", row["merge_commit"] + ":" + row["path"])
        assert row["merged"] and row["merged_at"] and row["submitted_blob"] == row["merge_blob"]
        actual = git(root, "ls-tree", main, "--", row["path"])
        row["current_blob"] = actual.split()[2] if actual else None
        row["same_on_current_main"] = row["current_blob"] == row["merge_blob"]
    result = {"current_main": main, "rows": rows}
    Path("new-merged-blobs.json").write_text(json.dumps(result, indent=2) + "\n")
    print("W40_PREVIOUS_MERGED=" + json.dumps(result, separators=(",", ":")))
