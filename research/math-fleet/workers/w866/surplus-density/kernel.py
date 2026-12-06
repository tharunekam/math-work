"""Check the counting theorem against the original upstream and W91 developments."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

checkout, formal, prior, upstream, result = (Path(p).resolve() for p in sys.argv[1:])
family = checkout/"research/math-fleet/workers/w866/surplus-density"
lower = prior/"research/math-fleet/workers/w91/runs/20261205-erdos30/lower"
out = result/"oleans"
out.mkdir(parents=True,exist_ok=True)
def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()
def sha(data):
    return hashlib.sha256(data).hexdigest()

pins = {"worker":git(checkout,"rev-parse","HEAD"),"upstream":git(upstream,"rev-parse","HEAD"),
        "prior":git(prior,"rev-parse","HEAD"),"formal":git(formal,"rev-parse","HEAD"),
        "mathlib":git(formal/".lake/packages/mathlib","rev-parse","HEAD")}
assert pins=={"worker":os.environ["GITHUB_SHA"],"upstream":"6844f13ce295ce0210b95de1690eb3bfbbe6f859",
   "prior":"efc9ee8a0ed9a62b872e402a3a81a144dfc70920","formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
   "mathlib":"0df444a360eaa60ab8c11dca51a86af692955474"}
native = subprocess.check_output([sys.executable,str(family/"replay.py")],text=True)
assert json.loads(native)==json.loads((family/"endpoint-replay.json").read_bytes())
source = upstream/"proofs/Erdos30.erdos_30.variants.isEquivalent_sqrt.lean"
assert git(upstream,"hash-object",str(source))=="8ed2adc868daf07a9a733253cff96c1ac111255b"
data=source.read_bytes()
assert sha(data)=="a3d815c66957a7937d9889501916ea4edb45bb2fd29f3a4d8df9de5420a4714c"
delimiter=b"\nend PNTConseq\n"
assert data.count(delimiter)==1
prefix=data[:data.index(delimiter)+len(delimiter)]+b"\nend PNTX_Conseq\n"
assert sha(prefix)=="cbc48296f4cc4c5b9ea1439e915668ab11c34b2d49bb225a680da29d9c679ac9"
analytic=result/"CanonicalPrimeCounts.lean"
analytic.write_bytes(prefix)
lean=shutil.which("lean")
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in version
paths=[out,formal/".lake/build/lib/lean"]+[p/".lake/build/lib/lean" for p in sorted((formal/".lake/packages").iterdir()) if p.is_dir()]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="1")
receipt={"pins":pins,"lean":version,"run":os.environ["GITHUB_RUN_ID"],"status":"running",
         "arithmetic":json.loads(native),"checked":[]}
def persist():
    (result/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
persist()
order=json.loads((family/"dependency-order.json").read_bytes())
assert len(order)==len(set(order))==34
files=[family/"SurplusCount.lean", analytic, *(lower/(n+".lean") for n in order),family/"SidonSurplusDensity.lean"]
for file in files:
    target=out/(file.stem+".olean")
    cmd=[lean,"-j1","-M6144","--root="+str(file.parent),"-o",str(target),str(file)]
    print("+",*cmd,flush=True)
    p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout,end="",flush=True)
    (result/(file.stem+".log")).write_text(p.stdout)
    entry={"module":file.stem,"sha256":sha(file.read_bytes()),"command":cmd,"exit":p.returncode,"stdout":p.stdout}
    receipt["checked"].append(entry)
    if p.returncode or re.search(r"(?:warning|error):",p.stdout,re.I):
        receipt["status"]="failed"
        persist()
        raise SystemExit("Compiler diagnostic in "+file.name)
    entry["olean_sha256"]=sha(target.read_bytes())
    persist()
reported=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",p.stdout,re.S))
expected={"chebyshev_asymptotic","W866.SurplusDensity.pointwise","W866.SurplusDensity.count_of_prime_block",
          "W866.SurplusDensity.theta_increment_eventually","W866.SurplusDensity.dyadic_surplus_count"}
assert set(reported)==expected
axioms={name:sorted(a.strip() for a in axioms.split(",") if a.strip()) for name,axioms in reported.items()}
assert all(set(a)<={"propext","Quot.sound","Classical.choice"} for a in axioms.values())
receipt.update(status="passed",axioms=axioms)
persist()
