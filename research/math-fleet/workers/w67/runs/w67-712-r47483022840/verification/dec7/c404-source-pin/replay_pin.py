"""Verify the pinned C404 kernel evidence against a math-work checkout."""
from argparse import ArgumentParser
from hashlib import sha1
from pathlib import Path
import json
import re

parser = ArgumentParser()
parser.add_argument("checkout", type=Path)
parser.add_argument("--evidence", type=Path, default=Path(__file__).resolve().parent)
arguments = parser.parse_args()
report = json.loads((arguments.evidence / "source-pinned-404-receipt.json").read_text())
provenance = json.loads((arguments.evidence / "git-provenance.json").read_text())


def object_hash(kind, data):
    return sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


commit = provenance["commit"]
assert object_hash("commit", commit["raw"].encode()) == commit["sha"] == report["source_commit"]
assert commit["raw"].splitlines()[0] == "tree " + report["root_tree"]
trees = {tree["sha"]: tree for tree in provenance["trees"]}
for tree in trees.values():
    assert not tree["truncated"]
    ordered = sorted(tree["tree"], key=lambda row: (row["path"] + ("/" if row["type"] == "tree" else "")).encode())
    raw = b"".join(row["mode"].lstrip("0").encode() + b" " + row["path"].encode()
                   + b"\0" + bytes.fromhex(row["sha"]) for row in ordered)
    assert object_hash("tree", raw) == tree["sha"]


def verify_file(source):
    current = report["root_tree"]
    for component in source["path"].split("/"):
        current = next(row["sha"] for row in trees[current]["tree"] if row["path"] == component)
    data = (arguments.checkout / source["path"]).read_bytes()
    assert object_hash("blob", data) == current == source["source_git_blob"]
    return data


receipts = report["module_receipts"]
sources = report["sources"]
assert len(receipts) == len(sources) == report["verified_source_modules"] == 58
modules = {receipt["module"] for receipt in receipts}
assert len(modules) == 58
for source, receipt in zip(sources, receipts, strict=True):
    data = verify_file(source)
    assert source["source_git_blob"] == receipt["source_git_blob"]
    assert receipt["exit_status"] == 0 and not receipt["stderr"]
    assert "warning:" not in receipt["stdout"].lower()
    assert receipt["lean_git"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    assert receipt["compiler_sha256"] == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
    assert not any(re.search(pattern, data, re.M) for pattern in
                   [rb"\bsorry\b", rb"\badmit\b", rb"^\s*axiom\s", rb"\bnative_decide\b"])
    for imported in re.findall(rb"^import\s+(FleetHelpers\.[A-Za-z0-9_.]+)", data, re.M):
        assert imported.decode() in modules
assert len(report["auxiliary"]) == 3
for source in report["auxiliary"]:
    data = verify_file(source)
    if source["path"].endswith("/kernel-404-receipts.json"):
        assert object_hash("blob", data) == report["original_kernel_receipts_git_blob"]
        assert json.loads(data) == receipts
assert "depends on axioms: [propext]" in receipts[-1]["stdout"]
cached = report["fresh_cached_import"]
assert cached["family_receipts_git_blob"] == report["original_kernel_receipts_git_blob"]
assert cached["exit_status"] == 0 and not cached["stderr"]
assert "depends on axioms: [propext]" in cached["stdout"]
print(json.dumps(dict(source_commit=report["source_commit"], source_modules=58,
                      auxiliary_files=3, git_tree_objects=len(trees),
                      custom_import_closure="complete"), sort_keys=True))
