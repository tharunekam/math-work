"""Verify the recovered stock commit in a disposable canonical Git checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path, help="a canonical clone containing the historical parent")
parser.add_argument("--canonical", help="also compare all registered input and checker blobs at this revision")
args = parser.parse_args()
receipt = json.loads((HERE / "receipt.json").read_bytes())
repo = args.checkout.resolve()


def git(*words):
    return subprocess.check_output(["git", "-C", str(repo), *words])


def git_blob(revision, path):
    row = git("ls-tree", revision, "--", path)
    return row.split()[2].decode() if row else None


bundle = HERE / "original-stock.bundle"
assert hashlib.sha256(bundle.read_bytes()).hexdigest() == receipt["bundle"]["sha256"]
git("bundle", "verify", str(bundle))
git("fetch", "--no-tags", "--no-write-fetch-head", str(bundle), receipt["bundle"]["ref"])
commit = receipt["actual_stock_commit"]
parent = receipt["actual_stock_parent"]
assert git("rev-parse", commit + "^").decode().strip() == parent
assert git("rev-parse", commit + "^{tree}").decode().strip() == receipt["actual_stock_tree"]
assert git("cat-file", "commit", commit) == (HERE / "original-commit.txt").read_bytes()
expected = sorted("A\t" + path for path in receipt["files"])
changes = git("diff-tree", "--no-commit-id", "-r", "--name-status", parent, commit)
assert sorted(changes.decode().splitlines()) == expected
patch = git("diff", "--no-ext-diff", "--no-renames", "--full-index", "--src-prefix=a/", "--dst-prefix=b/", parent, commit)
assert patch == (HERE / "two-leaves.patch").read_bytes()
assert hashlib.sha256(patch).hexdigest() == receipt["patch_sha256"]
for path, source in receipt["files"].items():
    assert git_blob(commit, path) == source["git_blob"]
    assert hashlib.sha256(git("show", commit + ":" + path)).hexdigest() == source["sha256"]
    print(source["registered_type"], source["sha256"])
if args.canonical:
    for path, bindings in receipt["canonical_bindings"].items():
        assert bindings["accepted_base"] and git_blob(parent, path) == bindings["accepted_base"]
        assert git_blob(args.canonical, path) == bindings["accepted_base"], path
    for path in receipt["files"]:
        assert git_blob(args.canonical, path) is None, path
    print(len(receipt["canonical_bindings"]), "registered, catalog and checker files match", args.canonical)
print("Verified the two-file original stock commit", commit)
