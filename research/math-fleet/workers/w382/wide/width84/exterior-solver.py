"""Record the exact SAT invocation and validate its LRAT file using the pinned Lean distribution."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

here=Path(__file__).resolve().parent
worker=here.parents[1]
output=Path(sys.argv[1]).resolve()
a,b=map(int,sys.argv[2:4])
reference,=(row for row in json.loads((here/"exterior-formulas.json").read_bytes()) if (row["a"],row["b"])==(a,b))
lean=Path(os.environ["W382_LEAN"]).resolve()
solver=lean.with_name("cadical")
verifier=worker/"census/opposed20/capacity/solver/ReplayLRAT.lean"
cnf=output/"formula.cnf"
proof=output/"exterior.lrat"
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()
def run(args,name,timeout):
    started=time.monotonic()
    with (output/name).open("wb") as log:
        status=subprocess.run(list(map(str,args)),stdout=log,stderr=subprocess.STDOUT,timeout=timeout).returncode
    return {"command":list(map(str,args)),"exit_status":status,"seconds":time.monotonic()-started,
            "log":name,"log_sha256":digest(output/name)}
def save():
    (output/"solver-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
compiler=subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in compiler and "819816b2" in compiler
assert digest(solver)=="8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce"
assert digest(cnf)==reference["cnf_sha256"]
receipt={"compiler":compiler,"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
         "formula":reference,"solver_sha256":digest(solver),"verifier_sha256":digest(verifier),
         "ordinary_unsat_theorem":"PENDING"}
receipt["solver"]=run([solver,"--lrat","--binary","-t","4800",cnf,proof],"cadical.log",4900)
rc=receipt["solver"]["exit_status"]
receipt["solver_verdict"]={0:"UNKNOWN",10:"SAT",20:"UNSAT"}.get(rc,"ERROR")
save()
if rc==10:
    model=[int(v) for line in (output/"cadical.log").read_text().splitlines() if line.startswith("v ") for v in line[2:].split()]
    points={v-1 for v in model if 1<=v<=90}
    assert sum(j<45 for j in points)>=21 and sum(j>=45 for j in points)>=21
    assert all((j in points)==bool(a & (1<<j)) and (89-j in points)==bool(b & (1<<j)) for j in range(6))
    assert all(any(i+k*d not in points for k in range(4)) for d in range(1,30) for i in range(90-3*d))
    receipt["counterexample"]=sorted(points)
    save()
    raise RuntimeError("Physical counterexample recorded")
if rc!=20:
    raise RuntimeError("No completed refutation; consult the preserved solver result")
assert proof.stat().st_size>0
receipt["proof_bytes"]=proof.stat().st_size
receipt["proof_sha256"]=digest(proof)
receipt["replay"]=run([lean,"-DwarningAsError=true","--run",verifier,cnf,proof],"replay.log",3000)
save()
assert receipt["replay"]["exit_status"]==0 and "accepted=true" in (output/"replay.log").read_text()
print(json.dumps(receipt),flush=True)
