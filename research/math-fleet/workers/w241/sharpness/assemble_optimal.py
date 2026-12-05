"""Check every certificate object, then compile the final unconditional geometric theorems."""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import time

WORKER=Path(os.environ["WORKER"]).resolve()
ROOT=WORKER/"sharpness"
BUILD=Path("build").resolve()
BRIDGE=Path("bridge").resolve()
RESULT=Path("verified").resolve()
ALLOWED={"propext","Classical.choice","Quot.sound"}
FINAL={
  "Conclusion":["W241Bounds.bounded_outcome_for_H2"],
  "SharpH2":["W241Bounds.sharp_joined_chains"],
  "SharpHexagon":["W241Bounds.sharp_H2_hexagon"],
  "ParityConverse":["W241Bounds.OrderedRun.all_even_iff_middle","W241Bounds.OrderedRun.bounded_even_iff_joined"],
  "OptimalHexagon":["W241Bounds.sharp_H2_hexagon_iff"],
  "OptimalShapes":["W241Bounds.sharp_H2_shapes_iff"],
}
ORDER=["Conclusion","OrderedRun","ConvexUnion","SeparatedInteriors","ConvexWitness","ParityWitness",
       "SharpH2","SharpHexagon","EndpointWitness","HexagonLower","FiniteLower","ExtremalH2",
       "OutcomeCriterion","SharpShapes","ParityConverse","OptimalHexagon","OptimalShapes"]
def save(path,obj):path.write_text(json.dumps(obj,indent=2)+"\n")
def sha(b):return hashlib.sha256(b).hexdigest()
def verify_numerical():
    d=runpy.run_path(str(ROOT/"check_sliced_bounds.py"))
    old,new=d["prepare"]()
    expected=len(old)
    for name,row in old.items():
        if name not in d["SPLITS"] and name!="Conclusion":
            d["V"]["check_record"](BUILD,row)
            record=json.loads((BUILD/"records"/(name+".json")).read_bytes())
            if record["stderr"] or "sorryAx" in record["stdout"]:raise ValueError("unclean original record: "+name)
    for name,row in new.items():
        if name!="SlicedConclusion":d["check_derived"](name,row)
        else:
            d["V"]["check_record"](BUILD,row)
            memo=json.loads((BUILD/"records"/(name+".json")).read_bytes())
            if memo["outer_provenance"]!=row or memo["stderr"] or "sorryAx" in memo["stdout"]:raise ValueError("wrong conclusion")
    if (BUILD/"BoundedRules.lean").read_bytes()!=b"\n"+(ROOT/"BoundedRules.lean").read_bytes():raise ValueError("geometric rule source drift")
    return {"original_modules":expected,"subdivided_modules":d["SPLITS"],"reconstructed":new}
def audit(log,name):
    lines=[line for line in log.splitlines() if line.startswith("'"+name+"' ")]
    if len(lines)!=1:raise ValueError("missing theorem axiom report: "+name)
    prefix="'"+name+"' depends on axioms: ["
    if lines[0]=="'"+name+"' does not depend on any axioms":return []
    if not lines[0].startswith(prefix) or not lines[0].endswith("]"):raise ValueError("invalid axiom report: "+name)
    axioms=lines[0][len(prefix):-1].split(", ")
    if not set(axioms)<=ALLOWED:raise ValueError("unexpected axiom: "+name)
    return axioms
def main():
    BRIDGE.mkdir(exist_ok=True);RESULT.mkdir(exist_ok=True)
    sources = RESULT / "geometric-sources"
    objects = RESULT / "geometric-objects"
    sources.mkdir(exist_ok=True)
    objects.mkdir(exist_ok=True)
    closure=verify_numerical();save(RESULT/"numerical-closure.json",closure)
    lean=os.environ["LEAN_BIN"]
    version=subprocess.check_output([lean,"--version"],text=True,encoding="utf-8").strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:raise ValueError("incorrect Lean kernel")
    env={**os.environ,"LEAN_PATH":os.pathsep.join((str(BRIDGE),str(BUILD),os.environ["MATHLIB_PATH"]))}
    report={"worker":os.environ["GITHUB_SHA"],"numerical_source":"b7dde29f7319a7658c94ff7d8fe452402436f169",
      "sliced_run":47548895234,"mathlib":os.environ["MATHLIB"],"lean":version,"modules":{},"verified":{},"complete":False}
    for name in ORDER:
        data=(b"import SlicedConclusion\n\n#print axioms W241Bounds.bounded_outcome_for_H2\n" if name=="Conclusion"
              else (ROOT/(name+".lean")).read_bytes())
        if re.search(rb"\b(sorry|admit|axiom|native_decide|sorryAx)\b",data):raise ValueError("unexpected proof escape: "+name)
        (BRIDGE/(name+".lean")).write_bytes(data)
        (sources / (name+".lean")).write_bytes(data)
        cmd=[lean,"-DwarningAsError=true","-o",name+".olean",name+".lean"]
        start=time.monotonic()
        proc=subprocess.run(cmd,cwd=BRIDGE,env=env,text=True,encoding="utf-8",capture_output=True)
        row={"source":sha(data),"command":cmd,"seconds":round(time.monotonic()-start,3),"exit":proc.returncode,
             "stdout":proc.stdout,"stderr":proc.stderr}
        report["modules"][name]=row
        save(RESULT/"official.json",report)
        print(name,"exit",proc.returncode,"seconds",row["seconds"],flush=True)
        if proc.stdout:print(proc.stdout,flush=True)
        if proc.stderr:print(proc.stderr,flush=True)
        if proc.returncode or proc.stderr or "sorryAx" in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
            raise ValueError("unverified bridge: "+name)
        row["artifact"]=sha((BRIDGE/(name+".olean")).read_bytes())
        row["objects"] = {}
        for artifact in sorted(BRIDGE.glob(name + ".olean*")):
            row["objects"][artifact.name] = sha(artifact.read_bytes())
            shutil.copyfile(artifact, objects / artifact.name)
        for theorem in FINAL.get(name,[]):report["verified"][theorem]=audit(proc.stdout,theorem)
    report["complete"]=True;report["exit"]=0
    save(RESULT/"official.json",report)
if __name__=="__main__":main()
