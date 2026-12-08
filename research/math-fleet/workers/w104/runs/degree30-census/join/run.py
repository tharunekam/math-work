"""Authenticate every upstream object, prove the upper bound, and reimport the original canonical result."""
from hashlib import sha256
from pathlib import Path
import json,os,re,subprocess,sys,zipfile

workspace=Path(os.environ["GITHUB_WORKSPACE"])
packet=Path(__file__).resolve().parent
pins=json.loads((packet/"PINS.json").read_bytes())
src=workspace/"degree30-exact"
out=workspace/"results"
for path in (src,out): path.mkdir(exist_ok=True,parents=True)
version=subprocess.check_output(["lean","--version"],text=True).strip()
objects={}
def digest(v): return sha256(v).hexdigest()
def acquire(name,p):
    file=workspace/(name+".zip")
    with file.open("wb") as f:
        subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{int(p['id'])}/zip"],stdout=f,check=True)
    if digest(file.read_bytes())!=p["sha256"]: raise ValueError("invalid archive "+name)
    return file
def add(z,prefix,name,rec):
    p=Path(name.replace(".","/")+".lean")
    data=z.read(prefix+str(p))
    binary=z.read(prefix+str(p.with_suffix(".olean")))
    hashes=dict(source_sha256=digest(data),olean_sha256=digest(binary))
    if rec["source_sha256"]!=hashes["source_sha256"] or rec.get("olean_sha256",hashes["olean_sha256"])!=hashes["olean_sha256"] or rec["exit_code"]!=0:
        raise ValueError("bad module "+name)
    if name in objects:
        if hashes!=objects[name]: raise ValueError("distinct versions of shared imported module "+name)
        return data
    (src/p).parent.mkdir(exist_ok=True,parents=True)
    (src/p).write_bytes(data);(src/p.with_suffix(".olean")).write_bytes(binary)
    objects[name]=hashes
    return data
canonical=acquire("original",dict(id=15937452935,sha256="378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153"))
with zipfile.ZipFile(canonical) as z:
    m=json.loads(z.read("results/degree22.json"))
    if m["commit"]!="157cbed6c3c875d61a8ac1dab2f89481815d81e4" or m["lean"]!=version:
        raise ValueError("original mathematical library pin")
    accepted={r["module"]:r for r in m["records"] if r["status"]=="accepted"}
    wanted=[n for n in accepted if n.startswith('OMAStatements.') or n.startswith('FleetResearch.W23.A401119.')]+["Degree22Foundation","FleetResearch.W23.A401119.FiveFamilyCount","FleetResearch.W23.A401119.Orbit",
        "FleetResearch.W23.A401119.Subfield","PackedWitness"]
    while wanted:
        name=wanted.pop()
        if name in objects: continue
        data=add(z,"degree22-complete/",name,accepted[name])
        wanted.extend(x for x in re.findall(r"^import ([\w.]+)",data.decode(),re.M) if x in accepted)
if objects["OMAStatements.S_oeis_a401119"]["source_sha256"]!="dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737":
    raise ValueError("original OMA statement changed")
specs=[("ground",pins["ground"],"results/ground30-verdict.json","degree30-ground/","reports"),
       ("chart",pins["chart"],"results/chart30-verdict.json","degree30-chart/","records")]
for s in range(8):
    specs.append((f"physical-{s}",pins["physical"][str(s)],"results/physical30-verdict.json","degree30-physical/","reports"))
for label,pin,verdict,prefix,key in specs:
    file=acquire(label,pin)
    with zipfile.ZipFile(file) as z:
        m=json.loads(z.read(verdict))
        if m["source_commit"]!=pin["commit"] or m["lean"]!=version or m["accepted"] is not True:
            raise ValueError("unverified prerequisite "+label)
        if label=="ground" and (m["ground_negative"],m["ground_surviving"],m["ground_residues"])!=(1779,21,32767):
            raise ValueError("ground coverage metadata")
        if label=="ground" and (m["base10_negative"],m["base10_surviving"])!=(47,13): raise ValueError("degree-10 restriction metadata")
        if label=="chart" and m["rows"]!=688149: raise ValueError("slot chart size")
        if label.startswith("physical-"):
            n=int(label.split("-")[1])
            if m["shard"]!=n or m["number"]!=3402+(n==0) or m["word_source"]!="44692cd9df9eaa1142f7a00601311fdad1ef4491":
                raise ValueError("different physical shard, word source, or row count")
        for name,report in m[key].items():
            if report["accepted"] is not True: raise ValueError("unaccepted object "+name)
            add(z,prefix,name,report)
required={"Degree30Chart","Degree30Lower","BaseFifteen","BaseTen","Degree30WitnessGlue"}
required.update(f"Physical30Shard{s}" for s in range(8))
if not required<=objects.keys(): raise ValueError("missing prerequisites: "+repr(required-objects.keys()))
(out/"accepted-objects.json").write_text(json.dumps(objects,indent=2,sort_keys=True)+"\n")
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(src),os.environ.get("LEAN_PATH","")]))
reports={}
good=True
for name,expected in [("Degree30NormalizationArithmetic",3),("Degree30NegativeIndex",1),("Degree30Normalization",1),("Degree30Ten",1),("Degree30Upper",2),("Degree30Exact",1),("FreshExact",1)]:
    p=src/(name+".lean")
    p.write_bytes((packet/p.name).read_bytes())
    opts=[] if name=="FreshExact" else ["-o",name+".olean"]
    cmd=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false",*opts,p.name]
    child=subprocess.run(cmd,cwd=src,env=env,capture_output=True,text=True)
    log=child.stdout+child.stderr;(out/(name+".log")).write_text(log)
    matches=re.findall(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    audits=[dict(theorem=t,axioms=[a.strip() for a in ax.split(",") if a.strip()]) for t,ax in matches]
    allowed={"propext","Classical.choice","Quot.sound"}
    ok=child.returncode==0 and len(audits)==expected and not any(t in log for t in ["error:","warning:","sorryAx"])
    ok=ok and len({r["theorem"] for r in audits})==len(audits) and all(len(r["axioms"])==len(set(r["axioms"])) and set(r["axioms"])<=allowed for r in audits)
    if name in ["Degree30Exact","FreshExact"]:
        ok=ok and len(audits)==1 and audits[0]["theorem"]=="MathFleet.W104.Degree30.dimension_thirty_exact" and set(audits[0]["axioms"])==allowed
    if name=="FreshExact":
        ok=ok and "MathFleet.W104.Degree30.dimension_thirty_exact : OMA.S_oeis_a401119.a 30 = 17" in " ".join(log.split())
    record=dict(accepted=ok,source_sha256=digest(p.read_bytes()),exit_code=child.returncode,audits=audits)
    if ok and opts: record["olean_sha256"]=digest(p.with_suffix(".olean").read_bytes())
    reports[name]=record
    print(name,record,flush=True)
    if not ok: print(log,flush=True);good=False;break
(out/"final-verdict.json").write_text(json.dumps(dict(accepted=good,source_commit=os.environ["GITHUB_SHA"],lean=version,
    goal="OMA.S_oeis_a401119.a 30 = 17",prerequisite_count=len(objects),pins=pins,reports=reports),indent=2)+"\n")
sys.exit(0 if good else 1)
