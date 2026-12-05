"""Replay the pinned upstream checker on the staged three-level dependency chain."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess

workspace = Path(os.environ["GITHUB_WORKSPACE"])
checker = workspace / "checker"
formal = workspace / "formal"
packet = Path(__file__).resolve().parent
results = workspace / "results" / "official"
results.mkdir(parents=True, exist_ok=True)
manifest = json.loads((packet / "manifest.json").read_bytes())
source_digests = {item["path"]: item["sha256"] for item in manifest["modules"]}
env = {key: value for key, value in os.environ.items()
       if not key.startswith(("GH_", "GITHUB_", "ACTIONS_", "OMA_"))}
env["OMA_FC"] = str(formal)

def head(repo):
    return subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()

assert head(checker) == manifest["upstream"]
assert head(formal) == manifest["formal"]
assert json.loads((checker / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == manifest["formal"]
entries = [
    ("OMAReductions/R_oeis_a401119_R1.lean", "reductions/oeis-a401119.R1.lean",
     "statements/oeis-a401119.lean", "OMA.R_oeis_a401119_R1.main", "type_of% @OMA.S_oeis_a401119.main"),
    ("OMAReductions/R_oeis_a401119_R1_H4_R1.lean", "reductions/oeis-a401119.R1.H4.R1.lean",
     "reductions/oeis-a401119.R1.lean", "OMA.R_oeis_a401119_R1_H4_R1.main", "OMA.R_oeis_a401119_R1.H4"),
    ("StandalonePositive.lean", "proofs/oeis-a401119.R1.H4.R1.H1.lean",
     "reductions/oeis-a401119.R1.H4.R1.lean", "OMA.solution", "OMA.R_oeis_a401119_R1_H4_R1.H1")]
entries.extend([
    ("OMAReductions/R_oeis_a401119_R1_H4_R1_H2_R1.lean", "reductions/oeis-a401119.R1.H4.R1.H2.R1.lean",
     "reductions/oeis-a401119.R1.H4.R1.lean", "OMA.R_oeis_a401119_R1_H4_R1_H2_R1.main", "OMA.R_oeis_a401119_R1_H4_R1.H2"),
    ("StandaloneRunGcd.lean", "proofs/oeis-a401119.R1.H4.R1.H2.R1.H1.lean",
     "reductions/oeis-a401119.R1.H4.R1.H2.R1.lean", "OMA.solution", "OMA.R_oeis_a401119_R1_H4_R1_H2_R1.H1"),
])
for src, rel, prerequisite, theorem, target in entries:
    dest = checker / rel
    dest.parent.mkdir(exist_ok=True)
    source = packet / "inputs" / src
    assert sha256(source.read_bytes()).hexdigest() == source_digests[src]
    assert not dest.exists() or dest.read_bytes() == source.read_bytes()
    shutil.copyfile(source, dest)
    receipt = results / (dest.stem + ".json")
    process = subprocess.run(["bash", "tools/check.sh", rel, str(receipt)], env=env, cwd=checker,
                             capture_output=True, text=True)
    (results / (dest.stem + ".stdout")).write_text(process.stdout)
    (results / (dest.stem + ".stderr")).write_text(process.stderr)
    verdict = json.loads(receipt.read_bytes())
    print(rel, source_digests[src], verdict.get("verdict"), verdict.get("reason"), flush=True)
    if process.returncode or verdict.get("verdict") != "accepted":
        print(json.dumps(verdict, indent=2), process.stderr[-5000:], flush=True)
        raise SystemExit(1)
    assert verdict["ok"] and verdict["prerequisite"] == prerequisite
    assert verdict["target"] == target and verdict["theorem"] == theorem
    assert sha256(dest.read_bytes()).hexdigest() == source_digests[src]
