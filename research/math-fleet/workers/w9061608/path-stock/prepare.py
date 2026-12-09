"""Recreate the five-file longest-path submission on its exact upstream base."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
area = Path(__file__).resolve().parent.parent
source_root = area / "path-reduction"
platform = runpy.run_path(str(area / "checker/prepare.py"))
git, inputs, canonical, result = (platform[k] for k in ("git", "inputs", "canonical", "result"))
manifest = json.loads((source_root / "manifest.json").read_bytes())
assert manifest["canonical_base"] == "64eeefc69e4afd73a9d56aa26f72e54bbb370e52", "unexpected original R2 base"
base = inputs["upstream"]
assert base == "3a8dd931a0a69d24259f169da4a17439b0322a72", "unexpected replay base"
assert git(canonical, "rev-parse", "HEAD") == base, "R2 checkout mismatch"
for path, blob in inputs["inputs"].items():
    assert git(canonical, "hash-object", path) == git(canonical, "rev-parse", "HEAD:" + path) == blob, path

paths = []
for item in manifest["files"]:
    path = item["path"]
    assert not git(canonical, "ls-tree", "HEAD", "--", path), path
    raw = (source_root / path).read_bytes()
    assert len(raw) == item["bytes"] and sha256(raw).hexdigest() == item["sha256"], path
    dest = canonical / path
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(raw)
    paths.append(path)
git(canonical, "add", "--sparse", "--", *paths)
git(canonical, "-c", "user.name=Math Fleet", "-c", "user.email=math-fleet@users.noreply.github.com",
    "commit", "-m", "Erdős 64: split by longest path and prove the four branches")
assert set(git(canonical, "diff", "--name-only", base, "HEAD").splitlines()) == set(paths)
assert not git(canonical, "status", "--porcelain")
platform["save"]("clean-tree.json", {"source_commit": git(root / "harness", "rev-parse", "HEAD"),
    "base": base, "original_manifest_base": manifest["canonical_base"], "commit": git(canonical, "rev-parse", "HEAD"), "tree": git(canonical, "rev-parse", "HEAD^{tree}"),
    "canonical_blobs": inputs["inputs"], "files": manifest["files"]})
for idx, path in enumerate(paths):
    output = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", path, "data/catalog.json"], cwd=canonical,
                            capture_output=True)
    (result / f"lint-{idx}.json").write_bytes(output.stdout)
    print(f"lint {idx} exit={output.returncode} {path}", output.stdout.decode("utf-8"), output.stderr.decode("utf-8", errors="replace"), flush=True)
if sys.argv[1:] == ["platform"]:
    platform["prepare_formal"]()
