"""Bind the read-only stock run to the exact fork commit and its canonical inputs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

source = Path("research/verification/erdos1052/session-a091-terminals/clean-d425/source-bindings.json")
info = json.loads(source.read_bytes())
packet = Path(os.environ["PACKET"])
results = Path("results")
results.mkdir(exist_ok=True)
(packet / "proofs").mkdir(parents=True, exist_ok=True)

def git(*args):
    return subprocess.check_output(["git", "-C", "checker", *args])

def ref(name):
    return git("rev-parse", name).decode().strip()

assert ref("HEAD") == info["candidate"] and ref("HEAD^") == info["base"]
assert ref("HEAD^{tree}") == info["tree"]
assert set(git("diff", "--no-renames", "--name-status", "HEAD^", "HEAD").decode().splitlines()) == set(info["clean_additions"])
for category in ("canonical_ancestors", "checker_blobs"):
    for path, blob in info[category].items():
        assert ref("HEAD:" + path) == blob == ref("HEAD^:" + path)
proofs = []
for name, digest in info["proofs"].items():
    path = "proofs/" + name
    data = git("show", "HEAD:" + path)
    assert hashlib.sha256(data).hexdigest() == digest
    (packet / path).write_bytes(data)
    parent = "reductions/" + name.removesuffix(".lean").rsplit(".", 1)[0] + ".lean"
    proofs.append({"target": path, "parent": parent, "parent_git_blob": info["canonical_ancestors"][parent]})
request = {"base": info["candidate"], "canonical": info["base"], "formal": info["FC"], "proofs": info["proofs"], "session": "sess-20261208-2219-d425"}
(packet / "request.json").write_text(json.dumps(request, indent=2) + "\n", encoding="utf-8")
(results / "sources.json").write_text(json.dumps({"proofs": proofs}, indent=2) + "\n", encoding="utf-8")
shutil.copyfile(source, results / "source-bindings.json")
shutil.copyfile("recorder/research/math-fleet/workers/w852/publication/registered83-5382/check_clean.py", packet / "check_batch.py")
