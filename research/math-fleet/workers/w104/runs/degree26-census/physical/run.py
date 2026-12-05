"""Authenticate the raw search and canonical model, then check one complete residue-class shard."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json,os,subprocess,sys,zipfile

workspace=Path(os.environ["GITHUB_WORKSPACE"])
packet=Path(__file__).resolve().parent
root=packet.parent
src=workspace/"degree26-physical"
imports=workspace/"original-objects"
out=workspace/"results"
data=workspace/"keys"
shard=int(sys.argv[1])
for path in (src,imports,out,data): path.mkdir(exist_ok=True,parents=True)
def digest(v): return sha256(v).hexdigest()
pins=json.loads((packet/"PINS.json").read_text())
if not 0<=shard<8: raise ValueError(shard)
def acquire(label,entry):
    target=workspace/(label+".zip")
    with target.open("wb") as f:
        subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{int(entry['id'])}/zip"],stdout=f,check=True)
    if digest(target.read_bytes())!=entry["sha256"]: raise ValueError("digest mismatch: "+label)
    return target
def export(zipfile_,prefix,mod,records):
    r=records[mod]
    path=Path(mod.replace(".","/")+".lean")
    content=zipfile_.read(prefix+str(path))
    body=zipfile_.read(prefix+str(path.with_suffix(".olean")))
    if digest(content)!=r["source_sha256"] or (r.get("olean_sha256") and digest(body)!=r["olean_sha256"]):
        raise ValueError(mod)
    (imports/path).parent.mkdir(exist_ok=True,parents=True)
    (imports/path).write_bytes(content)
    (imports/path.with_suffix(".olean")).write_bytes(body)
version=subprocess.check_output(["lean","--version"],text=True).strip()
original=acquire("original",dict(id=15937452935,sha256="378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153"))
with zipfile.ZipFile(original) as z:
    manifest=json.loads(z.read("results/degree22.json"))
    if manifest["commit"]!="157cbed6c3c875d61a8ac1dab2f89481815d81e4" or manifest["lean"]!=version:
        raise ValueError("original canonical input pin")
    reported={r["module"]:r for r in manifest["records"] if r["status"]=="accepted" and r["exit_code"]==0}
    for name in ["OMAStatements.S_oeis_a401119","Degree22Foundation"]:
        export(z,"degree22-complete/",name,reported)
model=acquire("model",pins["model"])
with zipfile.ZipFile(model) as z:
    manifest=json.loads(z.read("results/degree26-model-verdict.json"))
    if not manifest["accepted"] or manifest["source_commit"]!=pins["model"]["commit"] or manifest["lean"]!=version:
        raise ValueError("checked 26-bit model differs")
    for name in ["Degree26Foundation","Degree26Window"]:
        if not manifest["reports"][name]["accepted"]: raise ValueError(name)
        export(z,"degree26-model/",name,manifest["reports"])
raw=acquire("words",pins["physical"][str(shard)])
subprocess.run([sys.executable,"-I",str(root/"candidates.py"),str(data)],check=True)
# Check all immutable field-generator/file metadata independently of the incoming words.
with zipfile.ZipFile(raw) as z:
    if json.loads(z.read("coverage.json"))!=json.loads((data/"coverage.json").read_bytes()):
        raise ValueError("candidate sieve or ordering changed")
    (workspace/"raw.csv").write_bytes(z.read(f"witnesses-{shard}.csv"))
subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror",str(packet/"logs.cpp"),"-o",str(workspace/"logs")],check=True)
subprocess.run([str(workspace/"logs"),str(workspace/"raw.csv"),str(workspace/"logged.csv")],check=True)
# The chart's common module is identical across this stage and the full arithmetic graph.
chart=workspace/"chart-input"
subprocess.run([sys.executable,"-I",str(root/"chart/make.py"),str(data),str(chart)],check=True)
(src/"Degree26ChartData.lean").write_bytes((chart/"Degree26ChartData.lean").read_bytes())
subprocess.run([sys.executable,"-I",str(packet/"make.py"),str(data/"negative-keys.txt"),str(workspace/"logged.csv"),str(src),str(shard)],check=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(src),str(imports),os.environ.get("LEAN_PATH","")]))
reports={}
def check(name):
    path=src/(name+".lean");obj=path.with_suffix(".olean")
    args=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",obj.name,path.name]
    child=subprocess.run(args,cwd=src,env=env,capture_output=True,text=True)
    log=child.stdout+child.stderr;(out/(name+".log")).write_text(log)
    good=child.returncode==0 and obj.is_file() and not any(t in log for t in ["error:","warning:","sorryAx"])
    if name==f"Physical26Shard{shard}":
        good=good and f"'MathFleet.W104.Degree26.shard{shard}_sound' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
    r=dict(accepted=good,exit_code=child.returncode,source_sha256=digest(path.read_bytes()))
    if good: r["olean_sha256"]=digest(obj.read_bytes())
    reports[name]=r
    print(name,r,flush=True)
    if not good: print(log,flush=True)
    return good
good=check("Degree26ChartData") and check("Degree26WitnessGlue")
if good:
    with ThreadPoolExecutor(max_workers=2) as pool:
        good=all(list(pool.map(check,sorted(p.stem for p in src.glob(f"Physical26S{shard}P*.lean")))))
good=good and check(f"Physical26Shard{shard}")
(out/"physical26-verdict.json").write_text(json.dumps(dict(accepted=good,shard=shard,source_commit=os.environ["GITHUB_SHA"],
    raw= pins["physical"][str(shard)],model=pins["model"],lean=version,number=len((workspace/"raw.csv").read_text().splitlines())-1,
    reports=reports),indent=2)+"\n")
sys.exit(0 if good else 1)
