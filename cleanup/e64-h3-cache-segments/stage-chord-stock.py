"""Stage the exact chord-run H3 candidate in the five-file stock tree.
Run after unchanged path-stock/prepare.py platform. Preserve all other files.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

root = Path.cwd()
review = root / "harness/cleanup/e64-h3-cache-segments"
canonical = root / "canonical"
result = root / "result"
out = result / "chord-stock"
out.mkdir(parents=True, exist_ok=True)
manifest = result / "clean-tree.json"
m = json.loads(manifest.read_bytes())
(out / "original-clean-tree.json").write_bytes(manifest.read_bytes())
assert m["base"] == "3a8dd931a0a69d24259f169da4a17439b0322a72"
def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args], text=True).strip()
assert git("rev-parse", "HEAD") == m["commit"]
assert not git("status", "--porcelain")
source = review.parent / "e64-h3-packed-capacity/Candidate.lean"
subprocess.run([sys.executable, "-I", str(review / "jump_materialize.py"), str(source),
                str(review / "ChordJump.lean"), str(out)], check=True)
raw = (out / "JumpCandidate.lean").read_bytes()
digest = hashlib.sha256(raw).hexdigest()
assert len(raw) == 367333
assert digest == "aabe766c8b71edcff7410828b18953ea89fe1502035f01cf3b8f96acea5f3cc7"
item = m["files"][3]
path = item["path"]
assert path == "proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H3.lean"
assert hashlib.sha256((canonical / path).read_bytes()).hexdigest() == item["sha256"]
(canonical / path).write_bytes(raw)
git("add", "--sparse", "--", path)
assert git("diff", "--cached", "--name-only") == path
git("-c", "user.name=Math Fleet", "-c", "user.email=math-fleet@users.noreply.github.com",
    "commit", "--amend", "-m", "Erdos 64 longest-path split with certified chord-run H3")
assert set(git("diff", "--name-only", m["base"], "HEAD").splitlines()) == {f["path"] for f in m["files"]}
assert not git("status", "--porcelain")
item.update(bytes=len(raw), sha256=digest)
m.update(commit=git("rev-parse", "HEAD"), tree=git("rev-parse", "HEAD^{tree}"))
for f in m["files"]:
    assert hashlib.sha256((canonical / f["path"]).read_bytes()).hexdigest() == f["sha256"]
manifest.write_text(json.dumps(m, indent=2) + "\n", encoding="utf-8")
lint = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", path, "data/catalog.json"],
                      cwd=canonical, capture_output=True)
(out / "lint.json").write_bytes(lint.stdout)
(out / "lint.stderr").write_bytes(lint.stderr)
assert lint.returncode == 0, lint.stderr
verdict = json.loads(lint.stdout)
assert verdict["ok"] and verdict["theorem"] == "OMA.solution"
assert verdict["target"].endswith("_R2.H3")
print(json.dumps({"file":path, "sha256":digest, "commit":m["commit"],"lint":verdict}, indent=2))
