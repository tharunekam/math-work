"""Bind the three single-file candidates to the pinned checker, sources and ancestors."""
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

worker = Path("evidence/research/math-fleet/workers/w842/delivery")
canonical = Path("canonical")
formal = Path("formal")
out = Path("result")
request = json.loads((worker/"manifest.json").read_bytes())
pin = os.environ["CANONICAL"]
assert git("evidence", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
assert git(canonical, "rev-parse", "HEAD") == pin == request["canonical"]
assert git(formal, "rev-parse", "HEAD") == os.environ["FORMAL"]
assert json.loads((canonical/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == os.environ["FORMAL"]
assert git(canonical, "rev-parse", pin+":tools") == request["tools_tree"]
assert git(canonical, "rev-parse", pin+":data/catalog.json") == request["catalog"]
for path, expected in request["ancestors"].items():
    assert git(canonical, "rev-parse", pin+":"+path) == git(canonical, "hash-object", path) == expected
source_root = worker.relative_to("evidence")
for relative, binding in request["files"].items():
    src = worker/relative
    body = src.read_bytes()
    assert len(body) == binding["bytes"]
    assert sha256(body).hexdigest() == binding["sha256"]
    assert git("evidence", "rev-parse", "HEAD:"+str(source_root/relative)) == binding["git_blob"]
    assert not git(canonical, "ls-tree", pin, "--", relative)
    for dst in (canonical/relative, out/"sources"/relative):
        dst.parent.mkdir(exist_ok=True, parents=True)
        copyfile(src, dst)
        assert dst.read_bytes() == body
    assert git(canonical, "hash-object", relative) == binding["git_blob"]
(out/"inputs.json").write_text(json.dumps({"worker": os.environ["GITHUB_SHA"], "formal": os.environ["FORMAL"], **request}, indent=2)+"\n")
