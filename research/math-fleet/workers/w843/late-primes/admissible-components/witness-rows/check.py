from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import time

source, original, which, output = sys.argv[1:]
source, original, output = map(lambda p: Path(p).resolve(),(source,original,output))
output.mkdir(parents=True,exist_ok=True)
spec = json.loads((source/"manifest.json").read_bytes())
plan = spec["cases"][which]["modules"]
work = output/"sources"
subprocess.run(["node",str(source/"build.mjs"),str(original),which,str(source/"manifest.json"),str(work)],check=True)
core = (source/"Component.lean").read_bytes()
logic = (source/"WitnessRows.lean").read_bytes()
assert sha256(core).hexdigest()==spec["core"]
assert sha256(logic).hexdigest()==spec["logic"]
(work/"Component.lean").write_bytes(core)
(work/"WitnessRows.lean").write_bytes(logic)
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
declarations = {"Component":[], "WitnessRows":["Fleet687.Component.WitnessRows."+k for k in ["missingIndex","missingOfDivisor","avoidsOddOfRows"]]}
declarations.update({name:row["reports"] for name,row in plan.items()})
env = dict(os.environ,LEAN_PATH=str(work))
receipt={"worker":os.environ["GITHUB_SHA"],"kernel":version,"gap":int(which),"modules":{},"complete":False}
for name, reports in declarations.items():
    text = (work/(name+".lean")).read_text()
    command = ["lean","-DwarningAsError=true","-o",name+".olean",name+".lean"]
    begin = time.monotonic()
    result = subprocess.run(command,cwd=work,env=env,capture_output=True,timeout=1800)
    logs = result.stdout+result.stderr
    (output/(name+".log")).write_bytes(logs)
    ax = {}
    messages = logs.decode()
    for decl in reports:
        m = re.search("'"+re.escape(decl)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",messages)
        if m: ax[decl] = sorted(w.strip() for w in (m.group(1) or "").split(",") if w.strip())
    obj = work/(name+".olean")
    row={"source_sha256":sha256(text.encode()).hexdigest(),"command":command,"exit":result.returncode,
         "stdout_sha256":sha256(logs).hexdigest(),"seconds":round(time.monotonic()-begin,3),"axioms":ax,
         "object_sha256":sha256(obj.read_bytes()).hexdigest() if obj.exists() else None}
    accepted=(result.returncode==0 and obj.exists() and set(ax)==set(reports)
              and all(set(v)<={"propext","Quot.sound","Classical.choice"} for v in ax.values())
              and "warning:" not in messages and "sorryAx" not in messages)
    row["accepted"]=accepted
    receipt["modules"][name]=row
    (output/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(name,row["seconds"],accepted,messages,flush=True)
    if not accepted: raise RuntimeError(name+" failed")
receipt["complete"]=True
(output/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
