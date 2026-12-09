"""Check the degree-14 restriction, the degree-4 restriction and the named lower bound on the original OMA graph."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json,os,re,shutil,subprocess,sys,zipfile

workspace=Path(os.environ["GITHUB_WORKSPACE"]);packet=Path(__file__).resolve().parent
w23=workspace/"evidence/research/math-fleet/workers/w23/runs/20261204-a401119/formal"
source=workspace/"degree28-ground";cache=source;out=workspace/"results"
for p in (cache,source,out): p.mkdir(parents=True,exist_ok=True)
archive=workspace/"census-archive.zip"
def digest(v):return sha256(v).hexdigest()
if digest(archive.read_bytes())!="378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153":
    raise ValueError("incorrect authenticated canonical cache")
version=subprocess.check_output(["lean","--version"],text=True).strip()
with zipfile.ZipFile(archive) as z:
    m=json.loads(z.read("results/degree22.json"))
    if m["commit"]!="157cbed6c3c875d61a8ac1dab2f89481815d81e4" or m["lean"]!=version:
        raise ValueError("canonical input pin")
    inherited=set()
    for r in m["records"]:
        n=r["module"]
        if r["status"]!="accepted" or not (n.startswith("OMAStatements.") or n.startswith("FleetResearch.W23.A401119.") or n=="PackedWitness"):
            continue
        p=Path(r["path"]);body=z.read("degree22-complete/"+str(p))
        if p.is_absolute() or ".." in p.parts or r["exit_code"]!=0 or digest(body)!=r["source_sha256"]:raise ValueError(n)
        (cache/p).parent.mkdir(parents=True,exist_ok=True)
        (cache/p).write_bytes(body);(cache/p.with_suffix(".olean")).write_bytes(z.read("degree22-complete/"+str(p.with_suffix(".olean"))))
        inherited.add(n)
if digest((cache/"OMAStatements/S_oeis_a401119.lean").read_bytes())!="dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737":
    raise ValueError("incorrect registered definition")
subprocess.run([sys.executable,"-I",str(packet/"ground.py"),str(source)],check=True)
for mod in ["Degree28Four","Degree28NamedLower"]:shutil.copyfile(packet/(mod+".lean"),source/(mod+".lean"))
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(source),os.environ.get("LEAN_PATH","")]))
reports={}
def check(name):
    p=Path(name.replace(".","/")+".lean");file=source/p;obj=file.with_suffix(".olean")
    args=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",str(p.with_suffix(".olean")),str(p)]
    proc=subprocess.run(args,cwd=source,env=env,capture_output=True,text=True)
    log=proc.stdout+proc.stderr;(out/(name+".log")).write_text(log)
    matches=re.findall(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    audits=[dict(theorem=t,axioms=[a.strip() for a in ax.split(",") if a.strip()]) for t,ax in matches]
    allowed={"propext","Classical.choice","Quot.sound"}
    ok=proc.returncode==0 and obj.is_file() and not any(t in log for t in ["warning:","error:","sorryAx"])
    ok=ok and len({r["theorem"] for r in audits})==len(audits) and all(len(r["axioms"])==len(set(r["axioms"])) and set(r["axioms"])<=allowed for r in audits)
    if name in {"Degree28Four","BaseFourteen"}:ok=ok and len(audits)==2
    if name=="Degree28NamedLower":
        ok=ok and len(audits)==1 and audits[0]["theorem"]=="MathFleet.W104.Degree28.canonical_lower" and set(audits[0]["axioms"])==allowed
    reports[name]=dict(accepted=ok,exit_code=proc.returncode,source_sha256=digest(file.read_bytes()),audits=audits)
    if ok:reports[name]["olean_sha256"]=digest(obj.read_bytes())
    print(name,reports[name],flush=True)
    if not ok:print(log,flush=True)
    return ok
def materialize(name):
    if name in inherited or (name in reports and reports[name]["accepted"]):return True
    if not name.startswith("FleetResearch.W23.A401119."):raise ValueError("unrecognized W23 dependency "+name)
    p=Path(name.replace(".","/")+".lean")
    path=source/p;path.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(w23/(name.rsplit(".",1)[1]+".lean"),path)
    for m in re.findall(r"^import ([\w.]+)",path.read_text(),re.M):
        if m.startswith("FleetResearch.W23.A401119.") and not materialize(m):return False
    return check(name)
def report(good):
    (out/"ground28-verdict.json").write_text(json.dumps(dict(accepted=good,source_commit=os.environ.get("GITHUB_SHA","local"),
        lean=version,ground_negative=743,ground_surviving=13,ground_residues=16383,prerequisites=sorted(inherited),reports=reports),indent=2)+"\n")
small=check("Degree28Four")
# Use the isolated, previously checked H3 helper prefix; no old parent imports.
lower=check("Degree28NamedLower")
foundation=check("Ground14Data")
part_ok=False
if foundation:
    parts=sorted(p.stem for p in source.glob("Ground14*.lean") if p.stem!="Ground14Data")
    with ThreadPoolExecutor(max_workers=3) as pool:part_ok=all(list(pool.map(check,parts)))
full=part_ok and check("BaseFourteen")
good=small and lower and full;report(good);sys.exit(0 if good else 1)
