"""Verify the archived 19-file commit against its two parents and proof manifest."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
BUNDLE_SHA256 = "864ccec1fe4cba8470ae195004c30e0e1d3dec028abf59a4b0b52a0d7e1f2d94"
MANIFEST_SHA256 = "f04b6d21118f64706a719718e3037620c7a1417c936b70b5f0d763a570d3c5a8"


def require(test, description):
    if not test:
        raise SystemExit(f"Verification failed: {description}")


def verify(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])

    def tree_entries(treeish):
        entries = {}
        for entry in git("ls-tree", "-z", treeish).split(b"\0"):
            if entry:
                metadata, name = entry.split(b"\t", 1)
                entries[name.decode()] = metadata.decode()
        return entries

    manifest = (HERE / "eligible-batch-commit.json").read_bytes()
    bundle = HERE / "a354457-19.bundle"
    require(hashlib.sha256(manifest).hexdigest() == MANIFEST_SHA256, "manifest SHA-256")
    require(hashlib.sha256(bundle.read_bytes()).hexdigest() == BUNDLE_SHA256, "bundle SHA-256")
    spec = json.loads(manifest)
    head = spec["commit"]
    parents = [spec["parent"], spec["base"]]
    git("bundle", "verify", str(bundle))
    expected_ref = f"{head} refs/heads/verified-a354457-batch"
    require(git("bundle", "unbundle", str(bundle)).decode().strip() == expected_ref, "sole advertised ref")
    headers = git("cat-file", "commit", head).decode().split("\n\n", 1)[0].splitlines()
    require(headers[0] == "tree " + spec["tree"], "commit root tree")
    require([h[7:] for h in headers if h.startswith("parent ")] == parents, "ordered parents")
    git("merge-base", "--is-ancestor", parents[0], head)

    old_root = tree_entries(spec["base"])
    new_root = tree_entries(head)
    require(old_root.pop("proofs").startswith("040000 tree "), "base proofs tree mode")
    require(new_root.pop("proofs").startswith("040000 tree "), "candidate proofs tree mode")
    require(old_root == new_root, "all root entries other than proofs are identical")
    old_proofs = tree_entries(spec["base"] + ":proofs")
    new_proofs = tree_entries(head + ":proofs")
    files = spec["files"]
    expected = {f["path"].removeprefix("proofs/"): f for f in files}
    require(len(files) == len(expected) == 19, "19 distinct file paths")
    require(set(new_proofs) - set(old_proofs) == set(expected), "exactly the 19 specified additions")
    require(all(new_proofs.get(k) == v for k, v in old_proofs.items()), "all existing proofs retain mode and object ID")
    require(all(p.removeprefix("proofs/") not in new_proofs for p in spec["excluded"]), "both excluded paths absent")
    for name, record in expected.items():
        require(new_proofs[name] == "100644 blob " + record["git_blob"], record["path"] + " mode and blob")
        data = git("cat-file", "blob", f"{head}:{record['path']}")
        require(len(data) == record["bytes"], record["path"] + " byte count")
        require(hashlib.sha256(data).hexdigest() == record["sha256"], record["path"] + " SHA-256")
    print(f"Verified {head}, both parents, and all {len(files)} proof files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="repository with both parents already fetched")
    verify(parser.parse_args().repository)
