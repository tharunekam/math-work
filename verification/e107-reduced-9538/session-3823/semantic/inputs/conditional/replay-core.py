"""Recreate the eight projections and verify every object using a stock Lean release."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

p=argparse.ArgumentParser()
p.add_argument("release",type=Path,help="extracted Lean 4.33.1 release directory")
p.add_argument("--work",type=Path,help="new output directory (defaults to a temporary directory)")
p.add_argument("--memory",type=int,default=1800,help="Lean soft memory limit in MB")
options=p.parse_args()
root=Path(__file__).resolve().parent
release=options.release.resolve()
out=options.work.resolve() if options.work else Path(tempfile.mkdtemp(prefix="e107-conditional-"))
out.mkdir(parents=True,exist_ok=True)
assert not list(out.glob("*.olean")), "use a clean output directory"
env={**os.environ,"PATH":str(release/"bin")+os.pathsep+os.environ["PATH"],
     "LEAN_PATH":str(out)+os.pathsep+os.environ.get("LEAN_PATH",""),"LEAN_NUM_THREADS":"1"}
version=subprocess.check_output([release/"bin/lean","--version"],env=env,text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
names=["E107IntegratedReadIndex","CoreRegisteredH2","CoreSharedBridge","CoreTraceAndFleet","CoreAtomValue",
       "CoreRows","CoreChoices","CoreFinal"]
original=json.loads((root/"receipt.json").read_bytes())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
subprocess.run([sys.executable,root/"project-core.py",*[root/"inputs"/n for n in
               ("V6.lean","RegisteredParent.lean","Relation.lean","E107IntegratedReadIndex.lean")],out],check=True)
records=[]
for name in names:
    assert digest(out/(name+".lean")) == original["modules"][name]["source_sha256"], name
    for phase,cmd in [("compile",["lean","-j1",f"-M{options.memory}","-DElab.async=false",
                                  "-DwarningAsError=true","-o",name+".olean",name+".lean"]),
                      ("kernel",["leanchecker",name])]:
        at=time.monotonic()
        log=out/(name+"."+phase+".log")
        with log.open("wb") as f:
            res=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT)
        record={"module":name,"phase":phase,"argv":cmd,"exit":res.returncode,"seconds":round(time.monotonic()-at,3),
                "log_sha256":digest(log)}
        records.append(record)
        (out/"replay-results.json").write_text(json.dumps(records,indent=2)+"\n")
        print(name,phase,res.returncode,flush=True)
        if res.returncode:
            sys.exit(f"see {log}")
        if phase=="compile":
            record["object_sha256"]=digest(out/(name+".olean"))
        if name=="CoreFinal" and phase=="compile":
            data=log.read_text(encoding="utf-8")
            report=re.search(r"'OMA\.E107CompactProof\.target_from_checks' depends on axioms: \[([^\]]+)\]",data)
            assert report and sorted(x.strip() for x in report[1].split(","))==["Classical.choice","Quot.sound","propext"]
print("Checked the conditional implication and all eight objects.",out)
