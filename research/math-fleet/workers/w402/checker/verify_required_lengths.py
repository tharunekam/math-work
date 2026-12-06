"""Replay finite graph witnesses against stock Mathlib, retaining evidence for each independent declaration."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

worker, output=(Path(s).resolve() for s in sys.argv[1:])
output.mkdir(exist_ok=True,parents=True)
manifest=json.loads((worker/"checker/required-length-sources.json").read_bytes())
names=("SimpleCycleSearch","SmallWitnesses","MathlibWitnesses","MarkedDistances","RequiredLengths")
for name in names:
    raw=(worker/"exact-witnesses"/(name+".lean")).read_bytes()
    row=manifest[name]
    if (len(raw)!=row["bytes"] or hashlib.sha256(raw).hexdigest()!=row["sha256"] or
        hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!=row["blob"]):
        raise ValueError("source is not the immutable recorded original: "+name)
    (output/(name+".lean")).write_bytes(raw)
generic=["routeTest_iff","finish_iff","search_iff","validGraph_sound"]
(output/"AuditSearch.lean").write_text("import SimpleCycleSearch\n"+"".join(
    "#print axioms Erdos64.SmallWitness."+d+"\n" for d in generic))
names=(*names,"AuditSearch")
deps={"SimpleCycleSearch":[],"SmallWitnesses":["SimpleCycleSearch"],"MathlibWitnesses":["SmallWitnesses"],
      "MarkedDistances":["MathlibWitnesses"],"RequiredLengths":["MathlibWitnesses"],"AuditSearch":["SimpleCycleSearch"]}
env=dict(os.environ)
env["LEAN_PATH"]=str(output)+os.pathsep+env.get("LEAN_PATH","")
lean=shutil.which("lean")
version=subprocess.check_output([lean,"--version"],cwd=output,env=env,text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("unexpected pinned Lean compiler: "+version)
summary={}
for name in names:
    if any(not summary.get(pre,{}).get("passed") for pre in deps[name]):
        summary[name]={"passed":False,"reason":"required dependency did not compile"}; continue
    target=output/(name+".lean")
    cmd=[lean,"-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"]
    result=subprocess.run(cmd,cwd=output,env=env,capture_output=True,timeout=600)
    (output/(name+".stdout")).write_bytes(result.stdout)
    (output/(name+".stderr")).write_bytes(result.stderr)
    out=result.stdout.decode("utf8","backslashreplace")
    err=result.stderr.decode("utf8","backslashreplace")
    expected=re.findall(r"^#print axioms (\S+)",target.read_text("utf8"),re.M)
    reports={}
    for declaration in expected:
        m=re.search(r"'"+re.escape(declaration)+r"' depends on axioms: \[([^\]]*)\]",out)
        if m: reports[declaration]=[a.strip() for a in m[1].split(",") if a.strip()]
        elif "'"+declaration+"' does not depend on any axioms" in out: reports[declaration]=[]
    obj=output/(name+".olean")
    passed=(result.returncode==0 and obj.is_file() and len(expected)==len(reports) and
            not any(set(ax)-{"propext","Classical.choice","Quot.sound"} for ax in reports.values()))
    record={"passed":passed,"exit":result.returncode,"command":cmd,"lean":version,"source_sha256":hashlib.sha256(target.read_bytes()).hexdigest(),
            "axioms":reports,"object_sha256":hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    summary[name]=record
    print(out,err,sep="\n",flush=True)
    print("W402_SHARP_GRAPH_RESULT "+json.dumps({"module":name,**record}),flush=True)
(output/"results.json").write_text(json.dumps(summary,indent=2)+"\n")
if not all(row["passed"] for row in summary.values()): raise SystemExit(1)
