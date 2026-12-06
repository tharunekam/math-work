"""Compile each generated rooted extension theorem using the stock kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from generate_small_coverage import emit

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group",choices=["initial","first-five","middle-five","last-five"])
    args=parser.parse_args()
    root=Path(os.environ["GITHUB_WORKSPACE"]); packet=root/"driver"/"research/math-fleet/workers/w50/runs/20261204-erdos132"
    source=Path(__file__).resolve().parent
    out=root/"graded"
    out.mkdir()
    env=dict(os.environ,LEAN_PATH=str(out))
    candidates={"initial":[(1,None),(2,None),(3,None)],"first-five":[(4,0)],
                "middle-five":[(4,10)],"last-five":[(4,22)]}[args.group]
    for n,idx in candidates:
        emit(n,5,root/"published",out,idx)
    for name in ["HereditaryColourCore","HereditaryDecision"]:
        shutil.copyfile(source/(name+".lean"),out/(name+".lean"))
    kernel=subprocess.check_output(["lean","--version"],text=True).strip()
    if "4.33.1" not in kernel or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in kernel:
        raise ValueError("unexpected kernel")
    targets=[out/"HereditaryColourCore.lean",out/"HereditaryDecision.lean"]
    targets.extend(sorted(out.glob("FiveHereditary*.lean")))
    results={}
    for file in targets:
        name=file.stem
        cmd=["lean","-j1","-o",name+".olean",file.name]
        print(sha(file),"+"," ".join(cmd),flush=True)
        result=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=out/(name+".log"); log.write_bytes(result.stdout)
        print(result.stdout.decode("utf-8"),end="",flush=True)
        result.check_returncode()
        subprocess.run([sys.executable,str(packet/"checks/audit_lean_log.py"),str(file),str(log)],check=True)
        results[name]={"command":cmd,"source_sha256":sha(file),"object_sha256":sha(out/(name+".olean")),
                       "stdout_sha256":sha(log),"exit":0}
        (out/"checked.json").write_text(json.dumps({"kernel":kernel,"modules":results},indent=2)+"\n")
    print("Every generated rooted row theorem in the group passed, exit status 0",flush=True)

if __name__=="__main__":
    main()
