"""Check the 817 inverse thresholds against the original stock-accepted sieve source."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

RANK = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2]).resolve()
MATHLIB = Path(sys.argv[3]).resolve()
BASINS = RANK / "complete-basins"
TARGET = "OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1"
CANON = "OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1"
LEAN = os.environ["LEAN_BASIN_BINARY"]
MOD = OUT / "basin-modules"
MOD.mkdir(exist_ok=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
receipt = {"source_commit": os.environ["GITHUB_SHA"], "original_stock": 47722870712, "modules": {}}
digest = lambda b: hashlib.sha256(b).hexdigest()

def save():
    (OUT / "complete-basins.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")

def check(name, data, expected):
    path = MATHLIB / (name + ".lean")
    path.write_bytes(data)
    log = OUT / (name + ".log")
    start = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.run([LEAN, "-j1", "-o", str(MOD / (name + ".olean")), str(path)],
                              cwd=MATHLIB, stdout=stream, stderr=subprocess.STDOUT)
    text = log.read_text(errors="replace")
    findings = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text))
    pure = re.findall(r"'([^']+)' does not depend on any axioms", text)
    findings.update({key: "" for key in pure})
    found = {key: [axiom.strip() for axiom in value.split(",") if axiom.strip()]
             for key, value in findings.items()}
    accepted = proc.returncode == 0 and all(key in found and set(found[key]) <= allowed for key in expected)
    record = {"exit": proc.returncode, "seconds": round(time.monotonic() - start, 3),
              "sha256": digest(data), "accepted": accepted, "axioms": found}
    if accepted:
        record["olean_sha256"] = digest((MOD / (name + ".olean")).read_bytes())
    receipt["modules"][name] = record
    save()
    print(name, json.dumps(record), flush=True)
    if not accepted:
        errors = [row for row in text.splitlines() if "error:" in row]
        print("\n".join(errors[:12]) or text[-2500:], flush=True)
    return accepted

# Rebuild the copied proof's exact visible export, with its canonical predicate unfolded.
# The remaining bytes preserve every original numerical certificate and contributor credit.
with zipfile.ZipFile(OUT / "accepted.zip") as archive:
    verdict = json.loads(archive.read("slope19.verdict.json"))
    assert verdict["ok"] and verdict["file"] == "proofs/" + TARGET + ".H1.lean"
original = (RANK / "two-slope-split" / "proofs" / (TARGET + ".H1.lean")).read_bytes()
assert digest(original) == "ebf43d85953f823bcc25cb82468ba952ea2df99e15d9394bd55659f220cfdbec"
source = original.decode()
canonical_import = "import OMAReductions." + CANON.split(".")[1] + "\n"
canonical_export = "theorem OMA.solution : " + CANON + ".H1 := W854.LastRank19.slope19"
visible_export = """theorem W854.VerifiedBasinInput.original_slope19 :
    30841311 ≤ ((fun a : ℕ => max a (min 1748116320732
      (Nat.primeCounting' (19 * (a + 1322164) - 20868473) + 1)))^[850]) 1 :=
  W854.LastRank19.slope19"""
assert source.count(canonical_import) == source.count(canonical_export) == 1
rebound = source.replace(canonical_import, "").replace(canonical_export, visible_export)
assert CANON not in rebound and "import OMAReductions" not in rebound
names = ["BasinRanks" + str(i) for i in range(1, 12)]
for name in ["Basin", *names, "RegisteredBasins", "AllPositiveStarts"]:
    data = (BASINS / (name + ".lean")).read_bytes()
    targets = re.findall(r"^#print axioms (\S+)\s*$", data.decode(), flags=re.M)
    assert len(targets) == (3 if name == "Basin" else 8 if name in {"RegisteredBasins", "AllPositiveStarts"} else 1)
original_module = rebound.encode() + b"\n#print axioms W854.VerifiedBasinInput.original_slope19\n"
receipt.update({"original_sha256": digest(original), "derivative_sha256": digest(original_module),
                "changes": [canonical_import.rstrip(), canonical_export, visible_export],
                "lean_version": subprocess.check_output([LEAN, "--version"], text=True).strip()})
save()
env_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=MATHLIB, text=True).strip()
os.environ["LEAN_PATH"] = os.pathsep.join([str(MOD), str(OUT), env_path])
def authored(name):
    data = (BASINS / (name + ".lean")).read_bytes()
    targets = re.findall(r"^#print axioms (\S+)\s*$", data.decode(), flags=re.M)
    return check(name, data, targets)
generic = authored("Basin")
symbolic = generic and (OUT / "LeastCrossing.olean").is_file() and authored("RankThresholdInverse")
receipt["symbolic_inverse_complete"] = symbolic
save()
donor = check("W854Original19", original_module, ["W854.VerifiedBasinInput.original_slope19"])
if donor:
    blocks = [authored(name) for name in names]
else:
    blocks = []
joined = generic and len(blocks) == len(names) and all(blocks) and authored("RegisteredBasins")
if joined:
    joined = authored("AllPositiveStarts")
receipt["complete"] = joined
save()
if not joined or not symbolic:
    raise SystemExit(1)
