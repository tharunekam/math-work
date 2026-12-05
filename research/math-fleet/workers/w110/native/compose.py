"""Build the exact W110 heavy theorem and compose it with the already registered parent reduction."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

FORK="ef410961f6459cfd6e96d432b01d75a29b86fe0a"
ID="Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1"
PARENT="OMA.R_"+ID.replace(".","_")
SPLIT=ID+".H2.R1"
HEAVY="OMA.R_"+SPLIT.replace(".","_")
REDUCTION="reductions/"+SPLIT+".lean"
HASHES=["58ce6ecef7165f13ff9256c2386515f92ae303b93fb816e1b68cfde7db74c247",
"1568425b3909ac1f143e5f0b77762cd8d76b9b23f95299629bfabf58bc8991bd",
"bbe928747c57fe3cf5b59e784559a4e7f093f56230a7de39684a2b0b67a76693",
"01022def8c9b2fd94dd94e7982d1789b13b5c47939714845567e216007031b2c"]
RED_SHA="97c0641b4641363f839e3c34c8413d240203676da76c5b5e5c9c231cbf052695"
ALLOWED={"propext","Classical.choice","Quot.sound"}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def generate(fork,dest):
    red=(fork/REDUCTION).read_bytes()
    if digest(red)!=RED_SHA: raise ValueError("original reduction bytes")
    root=dest/"OMAReductions";root.mkdir(parents=True,exist_ok=True)
    (root/("R_"+SPLIT.replace(".","_")+".lean")).write_bytes(red)
    records={}
    for i,expected in enumerate(HASHES,1):
        target="proofs/"+SPLIT+f".H{i}.lean"
        original=(fork/target).read_bytes()
        if digest(original)!=expected: raise ValueError("original child bytes")
        source=original.decode()
        end=source.index("\n\n")
        if not all(line.startswith("import ") for line in source[:end].splitlines()): raise ValueError("missing import block")
        before,after=source[:end],source[end:]
        module=f"W110Child{i}"
        if source.count("theorem OMA.solution :")!=1 or "_root_." in source:raise ValueError("unexpected declarations")
        new=before+"\n\nnamespace "+module+"\n"+after+"\nend "+module+"\n"
        assert new.removeprefix(before+"\n\nnamespace "+module+"\n").removesuffix("\nend "+module+"\n")==after
        dest.joinpath(module+".lean").write_text(new)
        records[module]={"fork_path":target,"official_sha256":expected,"module_sha256":digest(new.encode())}
    kind="OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.H1"
    proof="\n".join("import W110Child"+str(i) for i in range(1,5))+"\n\n"
    proof+="namespace W110Vega13\n"
    proof+=f"theorem pentagonHeavy : {PARENT}.H2 :=\n  {HEAVY}.main\n"
    proof+="    "+" ".join(f"W110Child{i}.OMA.solution" for i in range(1,5))+"\n\n"
    proof+=f"theorem parent_of_pentagonLight (h : {PARENT}.H1) : {kind} :=\n  {PARENT}.main h pentagonHeavy\n"
    proof+="end W110Vega13\n\n#print axioms W110Vega13.pentagonHeavy\n#print axioms W110Vega13.parent_of_pentagonLight\n"
    dest.joinpath("W110Whole.lean").write_text(proof)
    return records
def env_for(ws):
    vars=json.loads((ws/"support/runtime.json").read_text())["vars"]
    env=os.environ.copy()
    for k,v in vars.items():env[k]=v.replace("@WORK@",str(ws)).replace("@TEMP@",os.environ["RUNNER_TEMP"])
    return env
def compile_all(ws,records):
    formal=ws/"formal";receipt=ws/"heavy-verdict";receipt.mkdir(exist_ok=True)
    modules=["OMAReductions/R_"+SPLIT.replace(".","_"),*(f"W110Child{i}" for i in range(1,5)),"W110Whole"]
    built=formal/".lake/build/lib/lean"
    outputs={}
    for name in modules:
        out=built/(name+".olean") if name.startswith("OMAReductions/") else formal/(name+".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        cmd=["lean","-j1","-DautoImplicit=false","-o",str(out.relative_to(formal)),name+".lean"]
        outputs[name]=out
        now=time.monotonic();log=receipt/(Path(name).name+".log")
        with log.open("w") as stream:
            q=subprocess.run(cmd,cwd=formal,env=env_for(ws),stdout=stream,stderr=subprocess.STDOUT)
        record=records.setdefault(name,{})
        record.update(command=cmd,exit=q.returncode,source_sha256=digest((formal/(name+".lean")).read_bytes()),
                      seconds=round(time.monotonic()-now,2))
        (receipt/"compilation.json").write_text(json.dumps(records,indent=2)+"\n")
        if q.returncode: raise RuntimeError(name+" failed: "+log.read_text()[-2000:])
        if not out.is_file():raise RuntimeError("missing checked Lean object")
        record["olean_sha256"]=digest(out.read_bytes())
        (receipt/"compilation.json").write_text(json.dumps(records,indent=2)+"\n")
    log=(receipt/"W110Whole.log").read_text()
    ax={}
    for target in ("W110Vega13.pentagonHeavy","W110Vega13.parent_of_pentagonLight"):
        m=re.search(re.escape(target)+r"'? depends on axioms:\s*\[([^\]]*)\]",log,re.S)
        if m:ax[target]=[a.strip() for a in m[1].split(",") if a.strip()]
        elif re.search(re.escape(target)+r"'? does not depend on any axioms",log):ax[target]=[]
        else:raise RuntimeError("missing axiom trace for "+target)
        if not set(ax[target])<=ALLOWED:raise RuntimeError("unapproved axioms")
    shutil.copyfile(formal/"W110Whole.lean",receipt/"W110Whole.lean")
    (receipt/"positive.json").write_text(json.dumps({"fork":FORK,"reduction_sha256":RED_SHA,
       "heavy_type":PARENT+".H2","parent_conditional_on":PARENT+".H1","axioms":ax,
       "version":subprocess.check_output(["lean","--version"],text=True).strip()},indent=2)+"\n")
    objects={}
    for module,object_path in outputs.items():
        for p in sorted(object_path.parent.glob(object_path.stem+".*")):
            if p.is_file() and (p.name.startswith(object_path.name) or p.suffix in (".ir",".ilean")):
                objects[str(p.relative_to(ws))]=digest(p.read_bytes())
    archive=receipt/"heavy-objects.tar.zst"
    subprocess.run(["tar","--sort=name","--mtime=@0","--owner=0","--group=0","-I","zstd -T2 -3",
                    "-cf",str(archive),*sorted(objects)],cwd=ws,check=True)
    (receipt/"heavy-object-manifest.json").write_text(json.dumps({"fork":FORK,"original_children":HASHES,
        "original_reduction":RED_SHA,"source_sha256":{n:r["source_sha256"] for n,r in records.items()},
        "files":objects,"archive":archive.name,"archive_sha256":digest(archive.read_bytes())},indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("fork",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--kernel",action="store_true")
    a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
    records=generate(a.fork.resolve(),a.output.resolve())
    if a.kernel:compile_all(Path(os.environ["GITHUB_WORKSPACE"]).resolve(),records)
    else:print(json.dumps(records,indent=2))
