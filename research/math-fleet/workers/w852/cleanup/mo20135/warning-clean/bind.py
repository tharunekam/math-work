"""Bind the one-line cleanup to its accepted proof and exact, pending counting statement."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess

here = Path(__file__).resolve().parent
p = json.loads((here / "inputs.json").read_text())
h = lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
git = lambda d, *args: subprocess.check_output(["git", "-C", d, *args], text=True).strip()
assert git("evidence","rev-parse","HEAD") == os.environ["GITHUB_SHA"]
assert git("canonical","rev-parse","HEAD") == p["canonical"] == os.environ["CANONICAL"]
assert git("formal","rev-parse","HEAD") == os.environ["FORMAL"]
assert git("submission","rev-parse","HEAD") == p["archive"]
assert json.loads(Path("canonical/data/catalog.json").read_text())["meta"]["upstreamCommit"] == os.environ["FORMAL"]
assert Path("formal/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
pool = Path("submission/verification/oma-publication")
old = pool / "proofs/mo-20135.lean"
statement = pool / "statements/mo-20135.lean"
new = here / "Solution.lean"
assert (h(old),h(statement),h(new)) == (p["original_sha256"],p["statement_sha256"],p["candidate_sha256"])
assert old.read_bytes().count(b"Set.mem_setOf_eq") == 1
assert old.read_bytes().replace(b"Set.mem_setOf_eq",b"Set.mem_ofPred_eq") == new.read_bytes()
receipt = json.loads((pool / "receipts/mo-20135.json").read_text())
assert receipt["verdict"] == "accepted" and receipt["target"] == os.environ["EXPECTED"]
target = Path("canonical/statements/mo-20135.lean")
present = target.exists()
if present:
    assert h(target) == p["statement_sha256"]
else:
    target.parent.mkdir(exist_ok=True)
    shutil.copyfile(statement,target)
solution = Path("canonical/proofs/mo-20135.lean")
solution.parent.mkdir(exist_ok=True)
shutil.copyfile(new,solution)
out = Path("result/sources")
out.mkdir(parents=True,exist_ok=True)
shutil.copyfile(new,out/"Solution.lean")
shutil.copyfile(statement,out/"CountingStatement.lean")
shutil.copyfile(here/"inputs.json",out/"inputs.json")
Path("result/prerequisite.json").write_text(json.dumps({"already_canonical":present,"git_blob":p["statement_blob"],"review":"previously accepted staged counting statement; pending human acceptance upstream"},indent=2)+"\n")
