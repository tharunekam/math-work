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


def preflight():
    ck = root/"checker"
    assert cmd(["git","rev-parse","HEAD"],ck) == "f174bf3fe32504980d836f7fc08fc0063673a3af"
    checkbytes(ck,parent,"4ba823558859560ac5ebbd104eeb82b2b038e402")
    checkbytes(ck,original,"0554d225fabe44df0201372760b1c0de36717496")
    assert cmd(["git","rev-parse","HEAD"],root/"formal")==os.environ["FORMAL"]
    for rel in (red,child):
        dest=ck/rel
        assert not dest.exists(), "candidate conflicts with canonical file: "+rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(worker/"candidate"/rel,dest)
        result=subprocess.run([sys.executable,"-I","tools/lint.py",rel,"data/catalog.json"],cwd=ck,text=True,capture_output=True)
        print(result.stdout,result.stderr,flush=True)
        key="reduction" if rel==red else "child"
        (evidence/(key+"-lint.json")).write_text(result.stdout,encoding="utf-8")
        assert result.returncode==0,(rel,result.stderr)


def run(key):
    ck = root/("oldfork" if key=="held" else "checker")
    filename = {"held":prior,"reduction":red,"child":child}[key]
    if key=="held":
        assert cmd(["git","rev-parse","HEAD"],ck)=="e76e224248eec988f70c51c6c008fc67f6afbfb2"
        assert cmd(["git","rev-parse","HEAD^"],ck)=="4adc9cf4ecb516b8b64e0c5bdc77c3a653e60fee"
        assert cmd(["git","diff","--name-only","HEAD^","HEAD"],ck)==filename
        checkbytes(ck,filename,"7fc697eb378eb7fc81eeef823261c8747ff0a606")
    checkbytes(ck,parent,"4ba823558859560ac5ebbd104eeb82b2b038e402")
    checkbytes(ck,original,"0554d225fabe44df0201372760b1c0de36717496")
    env=os.environ|{"OMA_FC":str(root/"formal")}
    args=["bash","tools/check.sh",filename,str(evidence/(key+"-verdict.json"))]
    rec={"checkout":cmd(["git","rev-parse","HEAD"],ck),"worker_commit":cmd(["git","rev-parse","HEAD"],root/"worker"),
         "file":filename,"source_blob":cmd(["git","hash-object",filename],ck),
         "source_sha256":hashlib.sha256((ck/filename).read_bytes()).hexdigest(),
         "formal":os.environ["FORMAL"],"mathlib":os.environ["MATHLIB"],
         "lean":cmd(["lean","--version"],root/"formal"),"command":args,"OMA_FC":env["OMA_FC"]}
    output(key+"-command.json",rec)
    test=subprocess.run(args,cwd=ck,env=env,capture_output=True,text=True)
    for name,body in (("stdout",test.stdout),("stderr",test.stderr)):
        (evidence/(key+"-"+name+".txt")).write_text(body,encoding="utf-8")
        print(body,flush=True)
    rec["exit_status"]=test.returncode
    output(key+"-command.json",rec)
    verdict=json.loads((evidence/(key+"-verdict.json")).read_text(encoding="utf-8"))
    print("STOCK_RECEIPT",key,json.dumps(rec),json.dumps(verdict),flush=True)
    assert test.returncode==0 and verdict["verdict"]=="accepted" and not verdict["errors"], verdict


if sys.argv[1]=="prepare":
    preflight()
else:
    run(sys.argv[1])
