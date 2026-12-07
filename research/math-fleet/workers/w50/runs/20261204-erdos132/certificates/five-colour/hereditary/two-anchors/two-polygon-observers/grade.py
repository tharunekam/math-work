"""Regenerate the signed integer identities, verify each generated input digest, and audit stock Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
subprocess.run(["node",str(here/"emit_observer_identities.mjs"),str(out)],check=True)
expected=json.loads((here/"generated-source-pins.json").read_text(encoding="utf8"))
for row in expected:
    data=(out/(row["name"]+".lean")).read_bytes()
    if hashlib.sha256(data).hexdigest()!=row["sha256"] or len(data)!=row["bytes"]:
        raise RuntimeError(row["name"])
for source in here.glob("*.lean"):
    shutil.copyfile(source,out/source.name)
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
version=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise RuntimeError(version)
receipt={"lean":version,"source":os.environ["GITHUB_SHA"],"modules":[],"complete":False}
names=["PolygonObserverIdentity","PolygonObserverSchema","PolygonObserverSoundness"]+[r["name"] for r in expected]+["PolygonObserverOutcome","PolygonObserverNorm"]
failed=set()
for name in names:
    source=(out/(name+".lean")).read_text(encoding="utf8")
    imports=set(re.findall(r"^(?:public )?import (\S+)",source,re.M))
    if failed & imports:
        failed.add(name)
        receipt["modules"].append({"name":name,"blocked":sorted(failed & imports)})
    else:
        cmd=["lean","-j1","-o",name+".olean",name+".lean"]
        run=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        stdout=run.stdout.decode("utf8");print(name,run.returncode,stdout,flush=True)
        allow={"propext","Classical.choice","Quot.sound"}
        reports=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",stdout))
        required=set(re.findall(r"^#print axioms ([\w.]+)",source,re.M))
        passing=run.returncode==0 and required<=reports.keys() and all(not (set(filter(None,(a.strip() for a in ax.split(","))))-allow) for ax in reports.values()) and "uses 'sorry'" not in stdout
        if not passing: failed.add(name)
        receipt["modules"].append({"name":name,"sha256":hashlib.sha256((out/(name+".lean")).read_bytes()).hexdigest(),"command":cmd,"exit":run.returncode,"stdout":stdout,"passed":passing})
    receipt["complete"]=name==names[-1] and not failed
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
if failed: raise SystemExit(1)
