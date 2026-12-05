"""Compile the finite prime certificates and mathematical consequences against the checked construction."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser=argparse.ArgumentParser()
parser.add_argument("--lean",type=Path,required=True)
parser.add_argument("--deps",required=True,help="Directories with the previously compiled construction and its imports")
parser.add_argument("--receipt",type=Path,required=True)
args=parser.parse_args()
base=Path(__file__).resolve().parent
lean=args.lean.resolve()
modules=["PrimeRulerDivisors","PrimeCheck","InteriorOrders","PrimeBandArithmetic","PartialOrderBounds",
         "RelativePrimeOrders","ObstructionPrimeGap","TruncatedOrders"]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
records=[]
with tempfile.TemporaryDirectory(dir=base) as temp:
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([temp,*[str(Path(x).resolve()) for x in args.deps.split(os.pathsep)]]))
    for module in modules:
        src=base/(module+".lean")
        obj=Path(temp)/(module+".olean")
        run=subprocess.run([str(lean),"-j1","-o",str(obj),str(src)],env=env,text=True,capture_output=True)
        log=run.stdout+run.stderr
        print(module,run.returncode,log,flush=True)
        if run.returncode or any(x in log for x in ["error:","warning:","sorryAx"]):
            raise RuntimeError(module)
        records.append(dict(module=module,sha256=sha(src),olean_sha256=sha(obj),exit=run.returncode,audit=log.splitlines()))
    probe=Path(temp)/"FreshCheck.lean"
    probe.write_text("import TruncatedOrders\n#print axioms Ramsey552.TruncatedOrders.realizes\n#print axioms Ramsey552.TruncatedOrders.asymptotic_degree\n")
    check=subprocess.run([str(lean),"-j1",str(probe)],env=env,capture_output=True,text=True)
    assert check.returncode==0 and "sorryAx" not in check.stdout+check.stderr
info={"lean":subprocess.check_output([str(lean),"--version"],text=True).strip(),"modules":records,
      "reimport":{"exit":check.returncode,"audit":check.stdout.splitlines()}}
args.receipt.write_text(json.dumps(info,indent=2)+"\n")
