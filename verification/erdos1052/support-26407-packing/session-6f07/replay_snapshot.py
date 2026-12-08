"""Build a source-bound research snapshot in topological order with stock Lean."""
import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("archive",type=Path)
parser.add_argument("output",type=Path)
args=parser.parse_args()
out=args.output.resolve()
out.mkdir(exist_ok=True,parents=True)
release=subprocess.check_output(["lean","--version"],text=True).strip()
assert "version 4.33.1," in release and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in release,release
report={"lean":release,"input_sha256":hashlib.sha256(args.archive.read_bytes()).hexdigest(),"modules":{}}
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    with tarfile.open(args.archive,"r:gz") as tar:
        for m in tar.getmembers():
            assert m.isfile() and re.fullmatch(r"[A-Za-z0-9]+\.lean",m.name),m.name
            (work/m.name).write_bytes(tar.extractfile(m).read())
    files={f.stem:f for f in work.glob("*.lean")}
    deps={name:set(re.findall(r"^(?:public )?import ([A-Za-z0-9.]+)",f.read_text(),re.M))&files.keys() for name,f in files.items()}
    env={**os.environ,"LEAN_PATH":str(work),"LEAN_NUM_THREADS":"1"}
    for n in graphlib.TopologicalSorter(deps).static_order():
        f=files[n];s=f.read_text();d={"source_sha256":hashlib.sha256(f.read_bytes()).hexdigest()};report["modules"][n]=d
        assert not re.search(r"\b(?:sorry|admit|native_decide|unsafe|axiom)\b",s),n
        failures=[k for k in deps[n] if report["modules"][k].get("status")!="passed"]
        if failures:d.update(status="blocked",imports=failures);continue
        for key,cmd in [("compiler",["lean","-j1","-M","650","-DElab.async=false","-DwarningAsError=true","-o",n+".olean",f.name]),("kernel",["leanchecker","-v",n])]:
            r=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            (out/(n+"."+key+".log")).write_text(r.stdout)
            d[key]={"command":cmd,"exit":r.returncode}
            if r.returncode:
                d["status"]="failed";print(n,key,r.returncode,r.stdout[-1800:],flush=True);break
        else:
            d.update(status="passed",olean_sha256=hashlib.sha256((work/(n+".olean")).read_bytes()).hexdigest())
            print(n,"passed",flush=True)
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
(out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
raise SystemExit(any(m.get("status")!="passed" for m in report["modules"].values()))
