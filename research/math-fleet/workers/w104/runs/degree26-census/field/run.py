"""Verify the physical field model, the degree-26 normalization arithmetic and the canonical lower bound."""
from hashlib import sha256
from pathlib import Path
import json,os,re,subprocess,sys,zipfile

workspace=Path(os.environ["GITHUB_WORKSPACE"])
packet=Path(__file__).resolve().parent
archive=workspace/"census-archive.zip"
original=workspace/"canonical-input"
source=workspace/"degree26-model"
out=workspace/"results"
for path in (source,out,original): path.mkdir(exist_ok=True,parents=True)
def digest(v): return sha256(v).hexdigest()
if digest(archive.read_bytes())!="378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153":
    raise ValueError("invalid upstream input ZIP")
version=subprocess.check_output(["lean","--version"],text=True).strip()
with zipfile.ZipFile(archive) as z:
    log=json.loads(z.read("results/degree22.json"))
    if log["commit"]!="157cbed6c3c875d61a8ac1dab2f89481815d81e4" or version!=log["lean"]:
        raise ValueError("canonical input pin")
    accepted={r["module"]:r for r in log["records"] if r["status"]=="accepted"}
    required=["Degree22Foundation","FleetResearch.W23.A401119.FiveFamilyCount"]
    seen=set()
    while required:
        mod=required.pop()
        if mod in seen: continue
        seen.add(mod);r=accepted[mod];p=Path(r["path"])
        s=z.read("degree22-complete/"+str(p))
        obj=z.read("degree22-complete/"+str(p.with_suffix(".olean")))
        if digest(s)!=r["source_sha256"] or r["exit_code"]!=0 or p.is_absolute() or ".." in p.parts:
            raise ValueError(mod)
        (original/p).parent.mkdir(parents=True,exist_ok=True)
        (original/p).write_bytes(s);(original/p.with_suffix(".olean")).write_bytes(obj)
        required.extend(x for x in re.findall(r"^import ([\w.]+)",s.decode(),re.M) if x in accepted)
    norm=z.read("degree22-complete/Degree22NormalizationArithmetic.lean").decode()
    norm=norm.replace("Degree22","Degree26").replace("4194303","67108863").replace("2047","8191").replace("2049","8193")
    (source/"Degree26NormalizationArithmetic.lean").write_text(norm)
if digest((original/"OMAStatements/S_oeis_a401119.lean").read_bytes())!="dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737":
    raise ValueError("official definition pin")
subprocess.run([sys.executable,"-I",str(packet/"model.py"),str(archive),str(source)],check=True)
lower="""import FleetResearch.W23.A401119.FiveFamilyCount
namespace MathFleet.W104.Degree26
open OMA.S_oeis_a401119 MathFleet.W23.A401119
theorem canonical_lower : 25 ≤ a 26 := by
  have lower := two_totient_add_one_le_a_of_mod_four (n:=26) (by decide) (by decide)
  rwa [show 2*Nat.totient (26/2)+1=25 by decide +kernel] at lower
#print axioms canonical_lower
end MathFleet.W104.Degree26
"""
(source/"Degree26Lower.lean").write_text(lower)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(source),str(original),os.environ.get("LEAN_PATH","")]))
reports={};all_ok=True
for name in ["Degree26Lower","Degree26NormalizationArithmetic","Degree26Foundation","Degree26Window"]:
    path=source/(name+".lean");obj=path.with_suffix(".olean")
    if name=="Degree26Window" and not reports["Degree26Foundation"]["accepted"]: continue
    cmd=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",obj.name,path.name]
    run=subprocess.run(cmd,cwd=source,env=env,capture_output=True,text=True)
    s=run.stdout+run.stderr;(out/(name+".log")).write_text(s)
    audits=[l for l in s.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
    count=3 if name=="Degree26NormalizationArithmetic" else 1
    good=run.returncode==0 and obj.exists() and len(audits)==count and not any(k in s for k in ["error:","sorryAx","warning:"])
    good=good and all("does not depend" in l or set(l.split("[")[-1].rstrip("]").split(", "))<={"propext","Classical.choice","Quot.sound"} for l in audits)
    reports[name]=dict(source_sha256=digest(path.read_bytes()),accepted=good,exit_code=run.returncode,audits=audits)
    if good: reports[name]["olean_sha256"]=digest(obj.read_bytes())
    print(name,reports[name],flush=True)
    if not good: print(s,flush=True);all_ok=False
(out/"degree26-model-verdict.json").write_text(json.dumps(dict(accepted=all_ok,source_commit=os.environ.get("GITHUB_SHA","local"),
    lean=version,modulus=67108935,original_modules=sorted(seen),reports=reports),indent=2)+"\n")
sys.exit(0 if all_ok else 1)
