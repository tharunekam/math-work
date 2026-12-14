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
platform = runpy.run_path(str(area / "path-stock/platform_prepare.py"))
git, inputs, canonical, result = (platform[k] for k in ("git", "inputs", "canonical", "result"))
manifest = json.loads((source_root / "manifest.json").read_bytes())
base = manifest["canonical_base"]
platform["save"]("preflight.json", {"expected_base": base, "actual_base": git(canonical, "rev-parse", "HEAD"), "expected_files": manifest["files"], "input_pins": inputs})
assert git(canonical, "rev-parse", "HEAD") == inputs["upstream"] == base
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
    "base": base, "commit": git(canonical, "rev-parse", "HEAD"), "tree": git(canonical, "rev-parse", "HEAD^{tree}"),
    "canonical_blobs": inputs["inputs"], "files": manifest["files"]})
for idx, path in enumerate(paths):
    output = subprocess.run([sys.executable, "-X", "utf8", "-I", "tools/lint.py", path, "data/catalog.json"], cwd=canonical,
                            capture_output=True)
    (result / f"lint-{idx}.json").write_bytes(output.stdout)
    (result / f"lint-{idx}.stderr").write_bytes(output.stderr)
    (result / f"lint-{idx}.exit").write_text(str(output.returncode) + "\n", encoding="utf-8")
    print(f"lint {idx} exit={output.returncode} {path}", output.stdout.decode("utf-8", errors="replace"), output.stderr.decode("utf-8", errors="replace"), flush=True)
if sys.argv[1:] == ["platform"]:
    platform["prepare_formal"]()
