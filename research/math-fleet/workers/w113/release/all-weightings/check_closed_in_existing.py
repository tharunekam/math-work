"""Compile the fully quantified mathematical statement in an existing, authenticated parent object tree."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

BASE=Path(__file__).resolve().parent
AXIOMS={"propext","Classical.choice","Quot.sound"}
REGION_ZIPS={"0":"19200bfdf31b81be5548df833da7d5f78469cb5eb121eda31a5d2bfa594761dd","4":"6ec33874f51db48a3f155db9f0298e0265a5f377bbcc0889acb2b55cc579d064","8":"2d2607b641dfff7aad76dace63a89794aad76234b0b5a4574b1dd9cf8901ae0c"}
H1_TYPE="OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1"
PARENT_TYPE="OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.H1"

def require(condition,message):
    if not condition:raise ValueError(message)

def sha(path):
    with path.open("rb") as stream:return hashlib.file_digest(stream,"sha256").hexdigest()

def member(z,name):
    matches=[p for p in z.namelist() if Path(p).name==name]
    require(len(matches)==1,"missing or ambiguous "+name)
    return z.read(matches[0])

def read_parent(path,digest):
    require(sha(path)==digest,"parent ZIP digest does not match official producer metadata")
    with zipfile.ZipFile(path) as z:
        v=json.loads(member(z,"verified.json"))
        require(hashlib.sha256(member(z,"Vega13Weighted.olean")).hexdigest()==v["olean_sha256"],"original parent object")
    require(v["verified"] and v["exit"]==0 and v["target"]=="Vega13Weighted.sparseHalf" and v["type"]==PARENT_TYPE,"wrong parent theorem")
    require(v["producers"]["light"]["run"]==47513623053 and v["producers"]["heavy"]["run"]==47512451845,"different parents")
    require(v["formal"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and v["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474" and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in v["lean"] and set(v["axioms"])<=AXIOMS,"pinned parent runtime")
    for key in ("light_original","light_replayed"):
        q=v[key]
        require(q["verified"] and q["target"]=="W113Vega13.pentagonLightVega13" and q["type"]==H1_TYPE and set(q["axioms"])<=AXIOMS,"light theorem")
        require(set(q["regions"])==set(REGION_ZIPS) and all(x["zip_sha256"]=="sha256:"+REGION_ZIPS[i] for i,x in q["regions"].items()),"original regional objects")
    require(v["heavy"]["archive_sha256"]=="a3969801402035b9c056d531a0d45f6c35b1405412b99d2113836e18b2d0f65b","heavy archive")
    return v

def authenticate_tree(formal,parent):
    original=parent["light_original"]
    for region in original["regions"].values():
        for name,digest in region["verified_files"].items():
            require(re.fullmatch(r"H1\w+\.(?:olean(?:\.[a-z]+)?|ir|ilean)",name) and sha(formal/name)==digest,"original regional file "+name)
    for path,digest in parent["heavy"]["files"].items():
        p=Path(path);require(p.parts[0]=="formal" and ".." not in p.parts and not p.is_absolute(),"heavy archive path")
        require(sha(formal.joinpath(*p.parts[1:]))==digest,"original heavy file "+path)
    for key in ("light_original","light_replayed"):
        mods=parent[key]["modules"]
        if all(r["exit"]==0 and sha(formal/(name+".olean"))==r["olean_sha256"] for name,r in mods.items()):
            return key
    raise ValueError("seven upper light objects do not match either complete accepted inventory")

def run(args):
    parent=read_parent(args.parent_zip,args.zip_sha256)
    actual=authenticate_tree(args.formal,parent)
    registry=json.loads((BASE/"source-registry.json").read_text())
    args.output.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ)
    for key in ("LEAN_PATH","LD_LIBRARY_PATH"):
        val=subprocess.check_output(["lake","env","sh","-c",'printf %s "$'+key+'"'],cwd=args.formal,text=True).strip()
        env[key]=os.pathsep.join([str(args.output),str(args.formal),val]) if key=="LEAN_PATH" else val
    version=subprocess.check_output(["lean","--version"],env=env,cwd=args.formal,text=True).strip()
    require(version==parent["lean"],"different Lean version")
    checked={}
    for key in ("conditional","homomorphism","closed"):
        r=registry["expected_outputs"][key];name=r["module"];src=BASE/(name+".lean")
        require(sha(src)==r["source_sha256"],"source mismatch "+name)
        with tempfile.TemporaryDirectory(dir=args.output) as temp:
            d=Path(temp);shutil.copyfile(src,d/src.name)
            obj=d/(name+".olean");cmd=["lean","-j1","-DautoImplicit=false","-o",obj.name,src.name]
            log=args.output/(name+".log")
            with log.open("wb") as f:
                ret=subprocess.run(cmd,env=env,cwd=d,stdout=f,stderr=subprocess.STDOUT)
            result=log.read_text(errors="replace");print(result,flush=True)
            require(ret.returncode==0,name+" failed")
            decls=[r["declaration"]]+(["Vega13Weighted.sparseHalfForEveryMap"] if key=="closed" else [])
            ax={}
            for decl in decls:
                m=re.search(re.escape(decl)+r"'? depends on axioms:\s*\[([^\]]*)\]",result)
                if m:xs=sorted(x.strip() for x in m.group(1).split(",") if x.strip())
                else:
                    require(re.search(re.escape(decl)+r"'? does not depend on any axioms",result),"absent theorem "+decl)
                    xs=[]
                require(set(xs)<=AXIOMS,"nonstandard axioms "+decl);ax[decl]=xs
            obj.replace(args.output/obj.name);shutil.copyfile(src,args.output/src.name)
            checked[name]={"source_sha256":sha(src),"olean_sha256":sha(args.output/obj.name),"log_sha256":sha(log),"axioms":ax}
    out={"verified":True,"scope":"all nonnegative original Vega13 unit weightings and every nonempty finite graph admitting an edge-preserving map to that fixed graph","parent_zip_sha256":args.zip_sha256,"light_object_inventory":actual,"lean":version,"modules":checked}
    (args.output/"fully-weighted-verdict.json").write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
    print(json.dumps(out),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--formal",type=Path,required=True);p.add_argument("--parent-zip",type=Path,required=True)
    p.add_argument("--zip-sha256",required=True);p.add_argument("--output",type=Path,required=True)
    args=p.parse_args();args.formal=args.formal.resolve();args.output=args.output.resolve();run(args)
