"""Bind the two exact reduction prerequisites and the reconstructed H1 to a clean local commit."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

root = Path.cwd()
source = root / "evidence" / "research/math-fleet/workers/w843/shared/w382-forward-h1"
old = root / "original" / "research/math-fleet/workers/w382/finset-package"
canonical = root / "canonical"
out = root / "result"
out.mkdir(exist_ok=True)
contract = json.loads((old / "windows/contract.json").read_bytes())
files = contract["files"]
base = "f214650ff54ec3381ae5051c35b1ad2fdf6460cc"

def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

if git(canonical, "rev-parse", "HEAD") != base or git(canonical, "status", "--porcelain"):
    raise ValueError("noncanonical or dirty checkout")
if git(root / "original", "rev-parse", "HEAD") != "b8bdf14d31155b93f43d9e1e2133921344b2b83a":
    raise ValueError("incorrect predecessor snapshot")
observed = {}
for path, expected in contract["canonical_inputs"].items():
    actual = blob((canonical / path).read_bytes())
    observed[path] = actual
    if path != "data/catalog.json" and actual != expected:
        raise ValueError("upstream required input changed at " + path)
manifest = []
for name in ("whole-interval", "dense-half", "half-capacity"):
    row = files[name]
    rel = row["file"]
    proof = name == "half-capacity"
    data = ((source / "candidate" / rel) if proof else (old / rel)).read_bytes()
    expected_sha = "493790a0e4cd0b5ae238dcf567aa7b22dd6b0f63426f44e4689ebffdbadb2393" if proof else row["sha256"]
    expected_blob = "0b7d60f2deca1765376770eb38101bded13f76ae" if proof else row["gitblob"]
    if sha256(data).hexdigest() != expected_sha or blob(data) != expected_blob:
        raise ValueError("unexpected source " + rel)
    path = canonical / rel
    if path.exists() and path.read_bytes() != data:
        raise ValueError("different canonical object at " + rel)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    manifest.append({"path": rel, "blob": expected_blob, "sha256": expected_sha, "bytes": len(data)})
git(canonical, "add", "--", *(v["path"] for v in manifest))
if git(canonical, "diff", "--cached", "--name-only"):
    git(canonical, "-c", "user.name=W843 checker", "-c", "user.email=checker@users.noreply.github.com",
        "commit", "-m", "Check the exact W382 45-site forward-capacity submission")
if git(canonical, "status", "--porcelain"):
    raise ValueError("harness checkout remains dirty")
for row in manifest:
    if git(canonical, "rev-parse", "HEAD:" + row["path"]) != row["blob"]:
        raise ValueError("staged object mismatch " + row["path"])
record = {"base": base, "clean_head": git(canonical, "rev-parse", "HEAD"),
          "tree": git(canonical, "rev-parse", "HEAD^{tree}"), "canonical_inputs": observed,
          "staged": manifest, "target": files["half-capacity"]["target"]}
(out / "stage.json").write_text(json.dumps(record, indent=2) + "\n")
shutil.copyfile(source / "candidate" / files["half-capacity"]["file"], out / "Candidate.lean")
