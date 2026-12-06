"""Compile the canonical degree-13 restriction using previously accepted original import objects."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import zipfile

workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
packet = Path(__file__).resolve().parent
archive = workspace/"census-archive.zip"
original = workspace/"canonical-input"
source = workspace/"degree26-ground"
results = workspace/"results"
for directory in (original, source, results):
    directory.mkdir(parents=True,exist_ok=True)
def digest(data): return sha256(data).hexdigest()
if digest(archive.read_bytes()) != "378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153":
    raise ValueError("degree-22 prerequisite ZIP failed authentication")
version=subprocess.check_output(["lean","--version"],text=True).strip()
with zipfile.ZipFile(archive) as z:
    inherited=json.loads(z.read("results/degree22.json"))
    if inherited["commit"]!="157cbed6c3c875d61a8ac1dab2f89481815d81e4" or inherited["lean"]!=version:
        raise ValueError("pinned canonical input changed")
    required={"OMAStatements.S_oeis_a401119","FleetResearch.W23.A401119.Subfield",
              "FleetResearch.W23.A401119.FiberScaling","FleetResearch.W23.A401119.PackedArithmetic","PackedWitness"}
    accepted=set()
    for row in inherited["records"]:
        if row["status"]!="accepted" or row["module"] not in required:
            continue
        path=Path(row["path"])
        if path.is_absolute() or ".." in path.parts: raise ValueError(path)
        body=z.read("degree22-complete/"+str(path))
        obj=z.read("degree22-complete/"+str(path.with_suffix(".olean")))
        if digest(body)!=row["source_sha256"] or row["exit_code"]!=0:
            raise ValueError("unverified input "+str(path))
        (original/path).parent.mkdir(parents=True,exist_ok=True)
        (original/path).write_bytes(body)
        (original/path.with_suffix(".olean")).write_bytes(obj)
        accepted.add(row["module"])
    if accepted!=required:
        raise ValueError(sorted(required-accepted))
    if digest((original/"OMAStatements/S_oeis_a401119.lean").read_bytes())!="dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737":
        raise ValueError("canonical input is not original")
subprocess.run([sys.executable,"-I",str(packet/"ground.py"),str(source)],check=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(source),str(original),os.environ.get("LEAN_PATH","")]))
reports={}
def check(name):
    out=source/(name+".olean")
    path=source/(name+".lean")
    cmd=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",out.name,path.name]
    p=subprocess.run(cmd,cwd=source,env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr
    (results/(name+".log")).write_text(log)
    # Lean may wrap the axiom list and change its ordering. Require the two
    # precise named declarations and exactly the original allowed axiom set.
    audits=[m.group(0).strip() for m in re.finditer(r"^'[^'\n]+' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)\s*$",log,re.M)]
    good=p.returncode==0 and out.is_file() and out.stat().st_size>0 and not any(token in log for token in ("warning:","error:","sorryAx"))
    if name=="BaseThirteen":
        expected={"MathFleet.W104.BaseThirteen."+decl for decl in ["qualifying_seed","qualifying_restriction"]}
        found={}
        for audit in audits:
            match=re.fullmatch(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",audit)
            if match:
                good=good and match.group(1) not in found
                found[match.group(1)]={a.strip() for a in match.group(2).split(",") if a.strip()}
        good=good and set(found)==expected and len(audits)==2 and all(a=={"propext","Classical.choice","Quot.sound"} for a in found.values())
    record=dict(source_sha256=digest(path.read_bytes()),exit_code=p.returncode,accepted=good,audits=audits)
    if good: record["olean_sha256"]=digest(out.read_bytes())
    reports[name]=record
    print(name,json.dumps(record),flush=True)
    if not good: print(log,flush=True)
    return good
def write_report(good):
    record=dict(accepted=good,source_commit=os.environ.get("GITHUB_SHA","local"),
        lean=version,ground_negative=601,ground_candidates=29,residue_count=8191,reports=reports)
    (results/"base13-verdict.json").write_text(json.dumps(record,indent=2)+"\n")
if not check("Ground13Data"):
    write_report(False);sys.exit(1)
parts=sorted(p.stem for p in source.glob("Ground13*.lean") if p.stem!="Ground13Data")
with ThreadPoolExecutor(max_workers=int(os.environ.get("GROUND13_JOBS","3"))) as pool:
    successes=list(pool.map(check,parts))
good=all(successes) and check("BaseThirteen")
write_report(good)
sys.exit(0 if good else 1)
