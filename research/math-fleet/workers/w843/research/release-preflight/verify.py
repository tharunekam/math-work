from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

evidence, canonical, output = (Path(x).resolve() for x in sys.argv[1:])
output.mkdir(exist_ok=True)
manifest = json.loads((evidence / "research/math-fleet/workers/w843/research/release-preflight/manifest.json").read_text())
def git(*args):
    return subprocess.check_output(["git", "-C", canonical, *args], text=True).strip()
assert git("rev-parse", "HEAD") == manifest["canonical"]
for name, expected in manifest["required_original_paths"].items():
    assert git("rev-parse", "HEAD:"+name) == expected
for name, key in [("tools/check.sh", "canonical_checker"), ("tools/lint.py", "canonical_lint")]:
    assert git("rev-parse", "HEAD:"+name) == manifest[key]
original = canonical / "proofs/Erdos687.erdos_687.parts.iii.R4.H1.lean"
assert git("hash-object", str(original)) == manifest["original"]
builder = evidence / "research/math-fleet/workers/w843/research/explicit-formula-split/build_remainder.mjs"
adapter = evidence / "research/math-fleet/workers/w843/research/explicit-formula-split/Remainder.lean"
reconstruction = output / "reconstructed-remainder.lean"
subprocess.run(["node", str(builder), str(original), str(adapter), str(reconstruction)], check=True)
assert reconstruction.read_bytes() == (evidence / manifest["members"][1]["src"]).read_bytes()
for row in manifest["members"]:
    path = canonical / row["path"]
    assert not path.exists()
    path.parent.mkdir(exist_ok=True)
    data = (evidence / row["src"]).read_bytes()
    assert len(data) == row["bytes"] <= 524288 and sha256(data).hexdigest() == row["sha256"]
    path.write_bytes(data)
    assert git("hash-object", str(path)) == git("--git-dir="+str(evidence/".git"), "rev-parse", "HEAD:"+row["src"])
git("add", "--sparse", "--", *(row["path"] for row in manifest["members"]))
tree = git("write-tree")
receipts = []
for index, row in enumerate(manifest["members"]):
    command = [sys.executable, "-I", "tools/lint.py", row["path"], "data/catalog.json"]
    run = subprocess.run(command, cwd=canonical, capture_output=True)
    (output / f"lint-{index}.stdout").write_bytes(run.stdout)
    (output / f"lint-{index}.stderr").write_bytes(run.stderr)
    verdict = json.loads(run.stdout)
    receipts.append({"path":row["path"], "sha256":row["sha256"], "bytes":row["bytes"], "command":command,
                     "exit":run.returncode,"theorem":verdict.get("theorem"),"errors":verdict.get("errors"),
                     "ok":verdict.get("ok"),"stdout_sha256":sha256(run.stdout).hexdigest()})
report = {"canonical":manifest["canonical"],"staged_tree":tree,"worker":git("--git-dir="+str(evidence/".git"),"rev-parse","HEAD"),
          "lint": manifest["canonical_lint"], "remainder_reproduced":True,"members":receipts}
(output/"preflight.json").write_text(json.dumps(report, indent=2)+"\n")
print("W843_PREFLIGHT="+json.dumps(report,separators=(",",":")), flush=True)
if not all(row["ok"] and row["exit"] == 0 for row in receipts):
    raise RuntimeError("at least one original lint rejection")
