"""Stage only R2, H1, H2 from the accepted stock replay; repair exactly four lints."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
area = root / "harness/research/math-fleet/workers/w9061608"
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
originals = manifest["files"][:3]
assert len(originals) == 3
repaired = []
for idx, item in enumerate(originals):
    path = item["path"]
    assert not git(canonical, "ls-tree", "HEAD", "--", path), path
    raw = (source_root / path).read_bytes()
    assert len(raw) == item["bytes"] and sha256(raw).hexdigest() == item["sha256"], path
    if idx == 0:
        for old, new in [(b"  letI : Fintype X := fx", b"  let : Fintype X := fx"), (b"  letI : DecidableRel K.Adj := dk", b"  let : DecidableRel K.Adj := dk")]:
            assert raw.count(old) == 1, path
            raw = raw.replace(old, new, 1)
    else:
        old = b"/-! A four- or eight-cycle in graphs of order three through twelve with at most two marked vertices. -/"
        assert raw.count(old) == 1, path
        raw = raw.replace(old, old.replace(b"/-!", b"/-", 1), 1)
    assert len(raw) == item["bytes"] - (2 if idx == 0 else 1)
    repaired.append({"path": path, "bytes": len(raw), "sha256": sha256(raw).hexdigest(), "original_sha256": item["sha256"]})
    saved = result / "sources" / path
    saved.parent.mkdir(parents=True, exist_ok=True)
    saved.write_bytes(raw)
    dest = canonical / path
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(raw)
    paths.append(path)
git(canonical, "add", "--sparse", "--", *paths)
git(canonical, "-c", "user.name=Math Fleet", "-c", "user.email=math-fleet@users.noreply.github.com",
    "commit", "-m", "Erdos 64: R2 and two proved children, lint-only repair")
assert set(git(canonical, "diff", "--name-only", base, "HEAD").splitlines()) == set(paths)
assert not git(canonical, "status", "--porcelain")
platform["save"]("clean-tree.json", {"source_commit": git(root / "harness", "rev-parse", "HEAD"),
    "base": base, "original_manifest_base": manifest["canonical_base"], "commit": git(canonical, "rev-parse", "HEAD"), "tree": git(canonical, "rev-parse", "HEAD^{tree}"),
    "canonical_blobs": inputs["inputs"], "files": repaired})
for idx, path in enumerate(paths):
    output = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", path, "data/catalog.json"], cwd=canonical,
                            capture_output=True)
    (result / f"lint-{idx}.json").write_bytes(output.stdout)
    print(f"lint {idx} exit={output.returncode} {path}", output.stdout.decode("utf-8"), output.stderr.decode("utf-8", errors="replace"), flush=True)
    assert output.returncode == 0 and json.loads(output.stdout)["ok"], path
if sys.argv[1:] == ["platform"]:
    platform["prepare_formal"]()
