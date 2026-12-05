"""Check the literal unconditional reducer against the registered upstream sources and native objects."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

WD=Path(os.environ.get("GITHUB_WORKSPACE",os.getcwd())).resolve()
E=WD/"evidence"
DIR=E/"research/math-fleet/workers/w113/release/all-weightings"
F=WD/"formal"
CHECKER=WD/"checker"
OUT=WD/"all-weightings-verdict"
PIN="cf897bde0934deb069a1b2205766a03c07f71a5c"
FORMAL="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB="0df444a360eaa60ab8c11dca51a86af692955474"
LEAN="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASEMOD="OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1"
MODS=("Vega13AllWeightsOfCases","Vega13SparseHalfOfMap")
AXIOMS={"Classical.choice","propext","Quot.sound"}

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def capture(args,cwd):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()

def require(ok,message):
    if not ok:raise ValueError(message)

def verify_source():
    registry=json.loads((DIR/"source-registry.json").read_text())
    parent=CHECKER/registry["original_parent_file"]
    reducer=CHECKER/registry["registered_child_reduction_file"]
    require(sha(parent)==registry["original_parent_file_sha256"] and sha(reducer)==registry["registered_child_reduction_file_sha256"],"registered input changed")
    pr=parent.read_text().split("def H1 : Prop :=",1)[1].split("\ndef H2 : Prop :=",1)[0].rstrip()
    guard_lines=pr.splitlines()[4:10]
    require(guard_lines==registry["discarded_hypotheses"],"public weighting restrictions changed")
    spec="def AllWeightings : Prop :="+("\n".join(pr.splitlines()[:4]+pr.splitlines()[10:]))
    body=reducer.read_text().split("theorem main : H1 → H2 →",1)[1].split("  suffices hgoal :",1)[1].split("\nend Helpers",1)[0].rstrip()+"\n"
    body="  suffices hgoal :"+body
    require(len(body.encode())==registry["unchanged_implementation_bytes"] and hashlib.sha256(body.encode()).hexdigest()==registry["unchanged_implementation_sha256"],"original theorem body differs")
    src=(DIR/"Vega13AllWeightsOfCases.lean").read_text()
    require(spec in src and body in src and ("  "+registry["strengthened_intro"]+"\n"+body) in src,"conditional theorem differs from source")
    for info in registry["expected_outputs"].values():
        require(sha(DIR/(info["module"]+".lean"))==info["source_sha256"],"registered module changed")
    return registry

def main():
    import re
    OUT.mkdir(exist_ok=True)
    reg=verify_source()
    require(capture(["git","rev-parse","HEAD"],CHECKER)==PIN,"checker revision")
    require(capture(["git","rev-parse","HEAD"],F)==FORMAL,"formal revision")
    require(capture(["git","rev-parse","HEAD"],F/".lake/packages/mathlib")==MATHLIB,"Mathlib revision")
    version=capture(["lean","--version"],F)
    require(LEAN in version,"Lean revision")
    dest=F/"OMAReductions";dest.mkdir(exist_ok=True)
    for p in sorted((CHECKER/"reductions").glob("*.lean")):
        shutil.copyfile(p,dest/("R_"+p.stem.replace(".","_")+".lean"))
    lakefile=F/"lakefile.toml"
    with lakefile.open("a") as stream:
        stream.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = {autoImplicit = true, relaxedAutoImplicit = true}\n')
    subprocess.run(["lake","build",BASEMOD],cwd=F,check=True)
    env=dict(os.environ)
    for key in ("LEAN_PATH","LD_LIBRARY_PATH"):
        value=capture(["lake","env","sh","-c","printf %s \"$"+key+"\""],F)
        env[key]=str(F)+":"+value if key=="LEAN_PATH" else value
    result={"lean":version,"formal":FORMAL,"mathlib":MATHLIB,"registered_upstream":PIN,"modules":{}}
    for key,mod in zip(("conditional","homomorphism"),MODS):
        source=F/(mod+".lean");shutil.copyfile(DIR/source.name,source)
        obj=F/(mod+".olean");log=OUT/(mod+".log")
        cmd=["lean","-j1","-DautoImplicit=false","-o",obj.name,source.name]
        start=time.monotonic()
        with log.open("wb") as out:
            p=subprocess.run(cmd,cwd=F,env=env,stdout=out,stderr=subprocess.STDOUT)
        trace=log.read_text(errors="replace");print(trace,flush=True)
        info={"source_sha256":sha(source),"log_sha256":sha(log),"command":cmd,"exit":p.returncode,"elapsed":round(time.monotonic()-start,3)}
        result["modules"][mod]=info
        (OUT/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
        require(p.returncode==0,mod+" failed")
        decl=reg["expected_outputs"][key]["declaration"]
        m=re.search(re.escape(decl)+r"'? depends on axioms:\s*\[([^\]]*)\]",trace)
        if m:ax=sorted(s.strip() for s in m.group(1).split(",") if s.strip())
        else:
            require(decl in trace and "does not depend on any axioms" in trace,"missing axiom trace")
            ax=[]
        require(set(ax)<=AXIOMS,"foreign axiom")
        info.update(object_sha256=sha(obj),axioms=ax)
        shutil.copyfile(obj,OUT/obj.name);shutil.copyfile(source,OUT/source.name)
    result["verified"]=True
    (OUT/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)

if __name__=="__main__":main()
