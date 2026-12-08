"""Compile the independent arithmetic theorems with the project's exact Mathlib and Lean."""
import concurrent.futures
import hashlib
import json
import os
import subprocess
from pathlib import Path

root = Path.cwd()
source = root / "worker" / os.environ["WORKER"] / "research"
mathlib = root / "mathlib"
evidence = root / "evidence"
evidence.mkdir(exist_ok=True)
targets = {
    "SingleDivisor": ["SierpinskiSingleDivisor.small_criterion"],
    "ReciprocalShift": ["SierpinskiShift.reciprocal_iff", "SierpinskiShift.of_normalized_factors"],
    "QuadraticDivisor": ["SierpinskiQuadraticDivisor.factor_criterion","SierpinskiQuadraticDivisor.solve_registered_progression"],
    "QuadraticResidueTable": ["SierpinskiScaledTable.row_conditions"],
    "CompositeFactorProducts": ["SierpinskiCompositeFactorProducts.cut25","SierpinskiCompositeFactorProducts.cut545","SierpinskiCompositeFactorProducts.cut2545"],
}

def get(args, cwd):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()

def verify(name):
    path = source / (name+".lean")
    content = path.read_bytes()
    actual = get(["git","hash-object",str(path)],root/"worker")
    audit = evidence / (name+"Audit.lean")
    audit.write_bytes(content+b"\n"+("\n".join("#print axioms "+n for n in targets[name])+"\n").encode())
    command=["lake","env","lean",str(audit)]
    cp=subprocess.run(command,cwd=mathlib,capture_output=True,text=True)
    (evidence/(name+"-stdout.txt")).write_text(cp.stdout)
    (evidence/(name+"-stderr.txt")).write_text(cp.stderr)
    rec={"theorems":targets[name],"source_sha256":hashlib.sha256(content).hexdigest(),"source_blob":actual,
         "worker_commit":get(["git","rev-parse","HEAD"],root/"worker"),
         "mathlib":get(["git","rev-parse","HEAD"],mathlib),"lean":get(["lean","--version"],mathlib),
         "command":command,"exit_status":cp.returncode,"stdout":cp.stdout,"stderr":cp.stderr}
    (evidence/(name+"-result.json")).write_text(json.dumps(rec,indent=2)+"\n")
    print("RESULT",name,json.dumps(rec),flush=True)
    return cp.returncode==0 and "sorryAx" not in cp.stdout and not cp.stderr

assert get(["git","rev-parse","HEAD"],mathlib)==os.environ["MATHLIB"]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    outcomes=list(pool.map(verify,targets))
if not all(outcomes):
    raise SystemExit(1)
