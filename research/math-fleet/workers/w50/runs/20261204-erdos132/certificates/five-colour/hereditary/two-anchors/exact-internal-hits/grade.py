"""Replay the immutable field/geometry imports and source-generated stock row checks."""
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

here=Path(__file__).resolve().parent
provider=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
stage=sys.argv[3]
out.mkdir(parents=True,exist_ok=True)
sources=json.loads((here/"original-sources.json").read_text(encoding="utf-8"))
manifest=json.loads((here/"rows.json").read_text(encoding="utf-8"))
own={"PolygonInternalHitCap.lean":"d98ba520423984296bdf1f307424f9ad368d7981e7d8cbb9efe43a0a7bb5690c","ExactInternalRows.lean":"bbb285607dee10bd29a6c08265ee8b0c2ae223062109ffeb95bdc1565c726928","InternalHitPages.lean":"1f4971b37e526d2e0c565b4c469c781ef855b837aa1ec1773a54beaf19f04499","emit.py":"133df83124c4ceddd36103a7b3124917e24ba663d24dacab1cedda193b2b1899"}
version=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise ValueError(version)
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
grade={"version":version,"sha":os.environ["GITHUB_SHA"],"provider":sources["commit"],"stage":stage,"sources":[]}
def digest(t):
    return hashlib.sha256(t).hexdigest()
def checked_read(path,sha):
    t=path.read_bytes()
    if digest(t)!=sha: raise ValueError((path,sha,digest(t)))
    return t
def lean(name,t):
    (out/(name+".lean")).write_bytes(t)
    cmd=["lean","-j1","-o",name+".olean",name+".lean"]
    p=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf-8")
    print(name,log,flush=True)
    reports=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log))
    expected=set(re.findall(r"^#print axioms ([\w.]+)",t.decode("utf-8"),re.M))
    found=set(reports)|{n.rsplit(".",1)[-1] for n in reports}
    extra={v.strip() for vlist in reports.values() for v in vlist.split(",") if v.strip()}-{"Quot.sound","propext","Classical.choice"}
    ok=p.returncode==0 and expected<=found and not extra and "uses 'sorry'" not in log
    grade["sources"].append({"name":name,"source_sha256":digest(t),"command":cmd,"stdout":log,"exit":p.returncode,"expected":sorted(expected),"passed":ok})
    (out/"receipt.json").write_text(json.dumps(grade,indent=2)+"\n",encoding="utf-8")
    if not ok: raise SystemExit(1)
for row in sources["modules"]:
    if stage=="physical" or row["module"]=="CircleSpokeTable":
        lean(row["module"],checked_read(provider/row["path"],row["sha256"]))
if stage=="physical":
    lean("PolygonInternalHitCap",checked_read(here/"PolygonInternalHitCap.lean",own["PolygonInternalHitCap.lean"]))
else:
    for name in ["ExactInternalRows","InternalHitPages"]:
        lean(name,checked_read(here/(name+".lean"),own[name+".lean"]))
    checked_read(here/"emit.py",own["emit.py"])
    spec=importlib.util.spec_from_file_location("emit",here/"emit.py")
    emit=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(emit)
    groups={"early":[7,8,9,10,12,14,15],"central":[13,18,20,24,30],"sixteen":[16],"twentytwo":[22]}
    for m in groups[stage]:
        row=next(r for r in manifest["rows"] if r["m"]==m)
        text=emit.source(m,row["p"]).encode()
        lean("SharpInternalRow"+str(m),text)
