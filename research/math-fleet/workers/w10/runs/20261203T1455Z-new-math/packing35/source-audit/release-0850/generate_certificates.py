"""Regenerate all four original-geometry certificates with CaDiCaL, then run the independent checker."""
from pathlib import Path
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
from model import corner, pair, rectangle, model_run

base=Path(__file__).resolve().parent
if len(sys.argv)!=2:
    raise SystemExit("Usage: python -B generate_certificates.py /path/to/cadical")
solver=str(Path(shutil.which(sys.argv[1]) or sys.argv[1]).resolve(strict=True))
corners=[rectangle(0,17,0,17),rectangle(0,17,18,35),rectangle(18,35,0,17),rectangle(18,35,18,35)]
patterns=[[(2,3),(3,0)],[(0,3),(3,2)],[(0,0),(0,2)],[(0,0),(2,0)]]
cases=[("corner9-proof",corner(9)[0],[1],()),("depth12-proof",*pair(12,12),()),("four2332-proof",corners,[2,3,3,2],()),("corner17-patterns-proof",*corner(17),patterns)]
refs=json.loads((base/"reference.json").read_bytes())
(base/"proofs").mkdir(exist_ok=True)
for name,groups,caps,deny in cases:
    found=model_run(name,groups,caps,solver,cert=True,denied=deny)
    assert found["status"]=="UNSAT",name
    proof=base/"runs"/(name+".lrat")
    cnf=base/"runs"/(name+".cnf")
    check=subprocess.run(["node",str(base/"check_lrat.mjs"),str(cnf),str(proof)],capture_output=True,check=True)
    result=json.loads(check.stdout)
    assert result["empty"] is True
    if hashlib.sha256(proof.read_bytes()).hexdigest()!=refs[name]["proof_sha256"]:
        raise SystemExit("Independent proof checked for "+name+"; the original pinned byte stream requires the recorded solver version/seed.")
    with proof.open("rb") as src, gzip.open(base/"proofs"/(name+".lrat.gz"),"wb") as dst:shutil.copyfileobj(src,dst)
subprocess.run([sys.executable,"-B",str(base/"replay.py")],check=True)
