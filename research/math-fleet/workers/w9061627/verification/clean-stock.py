"""Record canonical toolchain, source hashes, stdout, stderr and stock verifier results."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

root = Path.cwd()
worker = root / "worker" / os.environ["WORKER"]
evidence = root / "evidence"
evidence.mkdir(exist_ok=True)
red = "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean"
child = "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1.lean"
prior = "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean"
parent = "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.lean"
original = "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean"


def cmd(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def checkbytes(folder, path, expected):
    blob = cmd(["git","hash-object",path],folder)
    assert blob == expected,(path,blob,expected)


def output(file, data):
    (evidence/file).write_text(json.dumps(data, indent=2)+"\n",encoding="utf-8")


def run():
    ck=root/"checker"
    assert cmd(["git","rev-parse","HEAD"],ck)==os.environ["CLEAN"]
    assert cmd(["git","rev-parse","HEAD^"],ck)==os.environ["BASE"]
    assert cmd(["git","diff","--name-only","HEAD^","HEAD"],ck)==red
    checkbytes(ck,red,"a049f5f05df904e5426f3f41b9175cd979debd3f")
    checkbytes(ck,parent,"4ba823558859560ac5ebbd104eeb82b2b038e402")
    checkbytes(ck,original,"0554d225fabe44df0201372760b1c0de36717496")
    assert cmd(["git","rev-parse","HEAD"],root/"formal")==os.environ["FORMAL"]
    env=os.environ|{"OMA_FC":str(root/"formal")}
    lint=[sys.executable,"-I","tools/lint.py",red,"data/catalog.json"]
    check=["bash","tools/check.sh",red,str(evidence/"clean-verdict.json")]
    rec={"fork":"tharunekam/open-math-agents","requested_branch":"batch/w9061627-sierpinski-complementary-divisors-v3","head":os.environ["CLEAN"],
         "base":os.environ["BASE"],"path":red,"source_blob":"a049f5f05df904e5426f3f41b9175cd979debd3f",
         "source_sha256":hashlib.sha256((ck/red).read_bytes()).hexdigest(),"formal":os.environ["FORMAL"],
         "mathlib":os.environ["MATHLIB"],"lean":cmd(["lean","--version"],root/"formal"),
         "lint_command":lint, "command":check, "OMA_FC":env["OMA_FC"]}
    if sys.argv[1]=="verify":
        for key,args in [("lint",lint),("stock",check)]:
            ret=subprocess.run(args,cwd=ck,env=env,capture_output=True,text=True)
            (evidence/(key+"-stdout.txt")).write_text(ret.stdout)
            (evidence/(key+"-stderr.txt")).write_text(ret.stderr)
            rec[key+"_exit"]=ret.returncode
            print(key,ret.returncode,ret.stdout,ret.stderr,flush=True)
            output("command.json",rec)
            if ret.returncode:
                report = evidence / "clean-verdict.json"
                if key == "stock" and report.is_file():
                    print("CLEAN_STOCK_VERDICT", report.read_text(encoding="utf-8"), flush=True)
                raise SystemExit(ret.returncode)
        verdict=json.loads((evidence/"clean-verdict.json").read_text())
        print("CLEAN_STOCK_VERDICT",json.dumps(verdict),json.dumps(rec),flush=True)
        assert verdict["verdict"]=="accepted" and not verdict["errors"]

run()
