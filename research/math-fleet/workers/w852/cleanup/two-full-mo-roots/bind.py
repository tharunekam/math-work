"""Authenticate the exact published PR head and the current canonical stock checker."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

worker = Path("evidence/research/math-fleet/workers/w852/cleanup/two-full-mo-roots/")
request = json.loads((worker/(os.environ["TARGET"] + ".json")).read_bytes())
canonical = Path("canonical")
formal = Path("formal")
relative = "proofs/" + os.environ["TARGET"] + ".lean"
original = Path("submission") / relative
source = original
assert git("submission", "rev-parse", "HEAD") == request["submitted_commit"]
pin = os.environ["CANONICAL"]
assert git("evidence", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
assert git(canonical, "rev-parse", "HEAD") == pin == request["canonical"]
assert git(formal, "rev-parse", "HEAD") == os.environ["FORMAL"]
assert json.loads((canonical/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == os.environ["FORMAL"]
assert git(canonical, "rev-parse", pin + ":tools") == request["tools_tree"]
assert git(canonical, "rev-parse", pin + ":data/catalog.json") == request["catalog"]
for path, expected in request["ancestors"].items():
    assert git(canonical, "rev-parse", pin + ":" + path) == git(canonical, "hash-object", path) == expected
assert sha256((canonical/request["statement_path"]).read_bytes()).hexdigest() == request["statement_sha256"]
assert not git(canonical, "ls-tree", pin, "--", relative)
contents = source.read_bytes()
assert sha256(contents).hexdigest() == request["proof_sha256"]
target = canonical/relative
target.parent.mkdir(exist_ok=True)
target.write_bytes(contents)
proof_blob = git(canonical, "hash-object", "-w", relative)
assert proof_blob == request["proof_git_blob"]
git(canonical, "update-index", "--add", "--cacheinfo", "100644," + proof_blob + "," + relative)
assert git(canonical, "diff", "--cached", "--name-only").splitlines() == [relative]
out = Path("result")
(out/"sources").mkdir(parents=True, exist_ok=True)
(out/"sources/Solution.lean").write_bytes(contents)
(out/"inputs.json").write_text(json.dumps({
    "worker": os.environ["GITHUB_SHA"], "formal": os.environ["FORMAL"], **request
}, indent=2) + "\n")
