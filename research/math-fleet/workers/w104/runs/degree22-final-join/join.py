"""Rebuild the two remaining declarations against the 644 accepted archived objects."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import zipfile

workspace=Path(os.environ["GITHUB_WORKSPACE"])
packet=workspace/"evidence/research/math-fleet/workers/w104/runs/degree22-census"
source=workspace/"degree22-complete"
out=workspace/"results"
keep=workspace/"final-source"
for path in (source,out,keep):
    path.mkdir(exist_ok=True)
def digest(s):
    return hashlib.sha256(s).hexdigest()

archive=workspace/"census-archive.zip"
archive_sha=digest(archive.read_bytes())
if archive_sha!="378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153":
    raise ValueError("complete-census artifact digest mismatch")
version=subprocess.check_output(["lean","--version"],text=True).strip()
objects={}
with zipfile.ZipFile(archive) as z:
    original=json.loads(z.read("results/degree22.json"))
    if original["commit"]!="157cbed6c3c875d61a8ac1dab2f89481815d81e4" or original["lean"]!=version:
        raise ValueError("upstream origin or pinned Lean differs")
    for row in original["records"]:
        if row["status"]!="accepted":
            continue
        name=row["module"]
        path=Path(row["path"])
        if path.is_absolute() or ".." in path.parts:
            raise ValueError("bad archive path")
        src_data=z.read("degree22-complete/"+str(path))
        obj_data=z.read("degree22-complete/"+str(path.with_suffix(".olean")))
        if row["exit_code"]!=0 or digest(src_data)!=row["source_sha256"]:
            raise ValueError("missing accepted source "+name)
        (source/path).parent.mkdir(exist_ok=True,parents=True)
        (source/path).write_bytes(src_data)
        (source/path.with_suffix(".olean")).write_bytes(obj_data)
        objects[name]=dict(source_sha256=digest(src_data),olean_sha256=digest(obj_data))
    if len(objects)!=644 or not {"Degree22Upper","Degree22Chart","Degree22NegativeIndex",
            "BaseEleven","FleetResearch.W23.A401119.FiveFamilyCount"}<=objects.keys():
        raise ValueError("incomplete prerequisite closure")
    archived_root=z.read("degree22-complete/Degree22Exact.lean")
    if archived_root!=(packet/"Degree22Exact.lean").read_bytes():
        raise ValueError("the declared final theorem source changed")

canonical=source/"OMAStatements/S_oeis_a401119.lean"
if digest(canonical.read_bytes())!="dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737" or canonical.read_bytes()!=(workspace/"checker/statements/oeis-a401119.lean").read_bytes():
    raise ValueError("the canonical A401119 statement changed")
(out/"accepted-objects.json").write_text(json.dumps(objects,sort_keys=True,indent=2)+"\n")
env=dict(os.environ,LEAN_PATH=str(source)+os.pathsep+os.environ.get("LEAN_PATH",""))
cmd=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false"]
reports={}
def run(name,args):
    p=subprocess.run(cmd+args,cwd=source,env=env,capture_output=True,text=True)
    txt=p.stdout+p.stderr
    (out/(name+".log")).write_text(txt)
    print(name,txt,flush=True)
    records=[s for s in txt.splitlines() if "depends on axioms:" in s]
    ok=p.returncode==0 and len(records)==1 and not any(s in txt for s in ("sorryAx","warning:","error:"))
    if ok:
        axioms=set(records[0].split("[")[-1].rstrip("]").split(", "))
        ok=axioms<={"propext","Classical.choice","Quot.sound"}
    reports[name]=dict(argv=cmd+args,exit_code=p.returncode,audits=records,accepted=ok)
    return ok
ok=True
for name in ("Degree22Normalization","Degree22Exact"):
    p=source/(name+".lean")
    shutil.copyfile(packet/p.name,p)
    shutil.copyfile(p,keep/p.name)
    ok=run(name,["-o",name+".olean",p.name])
    if not ok:
        break
    shutil.copyfile(p.with_suffix(".olean"),keep/(name+".olean"))
    reports[name]["source_sha256"]=digest(p.read_bytes())
    reports[name]["olean_sha256"]=digest(p.with_suffix(".olean").read_bytes())
if ok:
    p=source/"FreshExact.lean"
    p.write_text("import Degree22Exact\n#check (MathFleet.W104.Degree22.dimension_twenty_two_exact : OMA.S_oeis_a401119.a 22 = 21)\n#print axioms MathFleet.W104.Degree22.dimension_twenty_two_exact\n")
    shutil.copyfile(p,keep/p.name)
    ok=run("FreshExact",[p.name])
    ok=ok and any("dimension_twenty_two_exact" in txt and "[propext, Classical.choice, Quot.sound]" in txt for txt in reports["FreshExact"]["audits"])
verdict=dict(accepted=ok,commit=os.environ["GITHUB_SHA"],lean=version,goal="OMA.S_oeis_a401119.a 22 = 21",archive_id=15937452935,archive_sha256=archive_sha,original_run=47521368130,accepted_prerequisite_count=len(objects),reports=reports)
(out/"final-verdict.json").write_text(json.dumps(verdict,indent=2)+"\n")
raise SystemExit(0 if ok else 1)
