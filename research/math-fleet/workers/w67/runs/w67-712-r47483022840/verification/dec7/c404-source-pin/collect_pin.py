"""Pin the completed C404 kernel bundle to an immutable math-work commit."""
from datetime import datetime, timezone
from hashlib import sha1
from pathlib import Path
import json
import re
import subprocess

root = Path(__file__).resolve().parents[1]
output = Path(__file__).resolve().parent
repository = root.parent / "workstore.git"
commit = "cd2bd8f602e0807b2544aaa9b947ded5467adffa"
prefix = "research/math-fleet/workers/w67/runs/w67-712-r47483022840"


def git_hash(kind, data):
    return sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def git(*arguments):
    return subprocess.check_output(["git", "--git-dir=" + str(repository), *arguments])


commit_data = git("cat-file", "commit", commit)
assert git_hash("commit", commit_data) == commit
tree_root = commit_data.splitlines()[0].decode().removeprefix("tree ")
trees = {}


def read_tree(tree_sha):
    if tree_sha in trees:
        return trees[tree_sha]
    raw = git("cat-file", "tree", tree_sha)
    assert git_hash("tree", raw) == tree_sha
    entries = []
    offset = 0
    while offset < len(raw):
        boundary = raw.index(b"\0", offset)
        mode, name = raw[offset:boundary].decode().split(" ", 1)
        child = raw[boundary + 1:boundary + 21].hex()
        entries.append(dict(mode=mode, path=name, sha=child,
                            type="tree" if mode == "40000" else "blob"))
        offset = boundary + 21
    tree = dict(sha=tree_sha, tree=entries, truncated=False)
    trees[tree_sha] = tree
    return tree


def resolve(path):
    current = tree_root
    for component in path.split("/"):
        current = next(entry["sha"] for entry in read_tree(current)["tree"]
                       if entry["path"] == component)
    return current


manifest_data = (root / "kernel-404-packet.json").read_bytes()
receipt_data = (root / "kernel-404-receipts.json").read_bytes()
manifest = json.loads(manifest_data)
receipts = json.loads(receipt_data)
sources = []
auxiliary = []
modules = {receipt["module"] for receipt in receipts}
assert len(receipts) == len(modules) == 58
receipt_index = 0
for item in manifest:
    data = (root / item["path"]).read_bytes()
    source_sha = git_hash("blob", data)
    assert source_sha == item["sha"]
    if item["path"].endswith(".lean"):
        destination = prefix + "/" + item["path"].removeprefix("src/")
        receipt = receipts[receipt_index]
        receipt_index += 1
        assert source_sha == receipt["source_git_blob"]
        assert receipt["lean_git"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
        assert receipt["compiler_sha256"] == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
        assert receipt["exit_status"] == 0 and receipt["stderr"] == ""
        assert "warning:" not in receipt["stdout"].lower()
        assert not any(re.search(pattern, data, re.M) for pattern in
                       [rb"\bsorry\b", rb"\badmit\b", rb"^\s*axiom\s", rb"\bnative_decide\b"])
        for imported in re.findall(rb"^import\s+(FleetHelpers\.[A-Za-z0-9_.]+)", data, re.M):
            assert imported.decode() in modules
        sources.append(dict(path=destination, source_git_blob=source_sha))
    else:
        destination = prefix + "/computations/marked-kernel/c404/" + item["path"]
        auxiliary.append(dict(path=destination, source_git_blob=source_sha))
    assert resolve(destination) == source_sha
assert receipt_index == 58
assert "depends on axioms: [propext]" in receipts[-1]["stdout"]

provenance = dict(commit=dict(sha=commit, raw=commit_data.decode(), tree=dict(sha=tree_root)),
                  trees=list(trees.values()))
provenance_path = output / "git-provenance.json"
provenance_path.write_text(json.dumps(provenance, indent=2) + "\n")
cached = json.loads((root / "cached-import-404-receipt.json").read_text())
assert cached["exit_status"] == 0 and cached["stderr"] == ""
assert cached["family_receipts_git_blob"] == git_hash("blob", receipt_data)
assert cached["source_git_blob"] == git_hash("blob", (root / "src/AuditC404.lean").read_bytes())
assert "depends on axioms: [propext]" in cached["stdout"]
report = dict(
    source_commit=commit, root_tree=tree_root,
    upstream_base="b4eeacb116ff0a966ecaf63ffd6bd90a6a7d5bb1",
    scope="Exact source and receipt pin of the complete 58-module C404 kernel bundle",
    pin_completed_at=datetime.now(timezone.utc).isoformat(),
    verified_source_modules=len(sources), verified_auxiliary_files=len(auxiliary),
    verified_git_tree_objects=len(trees), custom_import_closure="complete",
    original_kernel_receipts_git_blob=git_hash("blob", receipt_data),
    original_source_manifest_git_blob=git_hash("blob", manifest_data),
    git_tree_provenance_git_blob=git_hash("blob", provenance_path.read_bytes()),
    sources=sources, auxiliary=auxiliary, module_receipts=receipts,
    fresh_cached_import=cached,
)
(output / "source-pinned-404-receipt.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(dict(source_commit=commit, root_tree=tree_root,
                      source_modules=len(sources), auxiliary_files=len(auxiliary),
                      git_tree_objects=len(trees), custom_import_closure="complete"), sort_keys=True))
