"""Exercise the exact five submission paths through the clean workflow's sparse Git switch."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
META = json.loads((HERE / "clean.json").read_text())
READY = HERE.parent / "split" / "ready"


def check():
    yaml = (HERE / "verify-clean.yml").read_text()
    sparse = re.search(r"path: canonical\n.*?sparse-checkout: \|\n((?:            /[^\n]+\n)+)", yaml, re.S)
    if sparse is None:
        raise ValueError("canonical sparse checkout configuration missing")
    patterns = [line.strip() for line in sparse.group(1).splitlines()]
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        repo = Path(folder)

        def git(*args):
            return subprocess.check_output(["git", "-C", repo, *args], stderr=subprocess.PIPE)

        git("init", "-q")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        for path in ["tools/check.sh", META["prerequisite"], "proofs/other.lean"]:
            file = repo / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(b"base\n")
        git("add", ".")
        git("commit", "-qm", "Fixture base")
        git("sparse-checkout", "set", "--no-cone", *patterns)
        for path in META["files"]:
            file = repo / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes((READY / path).read_bytes())
        paths = sorted(META["files"])
        git("add", "--sparse", "--", *paths)
        tree = git("write-tree").decode().strip()
        head = git("commit-tree", tree, "-p", "HEAD", "-m", "Fixture submission").decode().strip()
        git("switch", "--detach", head)
        if git("status", "--porcelain"):
            raise ValueError("dirty fixture checkout")
        for path in paths:
            data = (repo / path).read_bytes()
            if hashlib.sha256(data).hexdigest() != META["files"][path]["sha256"]:
                raise ValueError("source missing or altered after sparse switch: " + path)
        return {"source_paths_and_sha256_verified_after_switch": len(paths),
                "clean_worktree_after_switch": True,
                "git_version": git("--version").decode().strip()}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
