"""Stage and verify the exact one-file force127 check on the pinned upstream tree."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

work = Path.cwd()
research = work / "research"
checker = work / "checker"
packet = work / os.environ["PACKET"]
results = work / "results"
binding_path = research / "verification/erdos1052/force127/windows-prewarm-1407/source-bindings.json"
binding = json.loads(binding_path.read_bytes())


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=checker, input=data)


def ref(revision):
    return git("rev-parse", revision).decode().strip()


base = binding["base"]
name = binding["proof_path"]
source = (research / binding["evidence_path"]).read_bytes()
assert ref("HEAD") == base
assert not git("status", "--porcelain").strip()
assert hashlib.sha256(source).hexdigest() == binding["sha256"]
assert git("hash-object", "--stdin", data=source).decode().strip() == binding["proof_blob"]
assert not git("ls-tree", base, "--", name).strip()
assert json.loads((checker / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == binding["formal"]
for path, blob in binding["checker_blobs"].items():
    assert ref(base + ":" + path) == blob
    if path.startswith("tools/") or path.startswith("data/"):
        assert git("hash-object", "--", path).decode().strip() == blob
for path, blob in binding["ancestors"].items():
    assert ref(base + ":" + path) == blob
    assert git("hash-object", "--", path).decode().strip() == blob

target = checker / name
target.parent.mkdir(exist_ok=True)
target.write_bytes(source)
git("add", "--", name)
tree = git("write-tree").decode().strip()
assert tree == binding["tree"]
commit_object = binding["commit_object"].encode()
assert commit_object.splitlines()[:2] == [("tree " + tree).encode(), ("parent " + base).encode()]
candidate = git("hash-object", "-t", "commit", "-w", "--stdin", data=commit_object).decode().strip()
assert candidate == binding["candidate"]
git("update-ref", "HEAD", candidate, base)
assert ref("HEAD^") == base
assert git("diff", "--no-renames", "--name-status", base, candidate).decode().splitlines() == ["A\t" + name]
assert not git("status", "--porcelain").strip()

requested = subprocess.check_output([sys.executable, "-I", "tools/proof_checkout.py", "--prerequisites", name], cwd=checker, text=True).splitlines()
found = {path for path in requested if git("ls-tree", base, "--", path).strip()}
assert found == set(binding["ancestors"]), (found, binding["ancestors"])
lint = subprocess.check_output([sys.executable, "-I", "tools/lint.py", name, "data/catalog.json"], cwd=checker)
result = json.loads(lint)
assert result["ok"] and not result["errors"] and result["theorem"] == "OMA.solution"
assert result["target"] == binding["target"] and result["prerequisite"] in found
results.mkdir(exist_ok=True)
(results / "initial-lint.json").write_bytes(lint)
shutil.copyfile(binding_path, results / "source-bindings.json")
(packet / name).parent.mkdir(parents=True, exist_ok=True)
(packet / name).write_bytes(source)
request = {"base": candidate, "canonical": base, "formal": binding["formal"], "proofs": {target.name: binding["sha256"]}, "session": "sess-20261208-1407-e5e9"}
(packet / "request.json").write_text(json.dumps(request, indent=2) + "\n", encoding="utf-8")
shutil.copyfile(work / "recorder/research/math-fleet/workers/w852/publication/registered83-5382/check_clean.py", packet / "check_batch.py")
print("Verified single-file commit", candidate, "on", base, "with", len(found), "canonical ancestors.")
