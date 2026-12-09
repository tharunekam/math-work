"""Check a consecutive slice of the audited original six-row bank and its palette selector stream."""
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

ROOT=Path("research/lefttosolve/Erdos19.erdos_19")
HERE=Path(__file__).resolve().parent
WORKER=Path("worker/research/math-fleet/workers/w9061618/research")
CHECKER=Path("checker")/ROOT/"complete-palette-verification"
CORE=Path("palette")/ROOT/"two-pass-palette"
OUT=Path("part"); OUT.mkdir(exist_ok=True)
compile_lean=runpy.run_path(str(CHECKER/"complete-palette.py"))["compile_module"]
kernel=Path(os.environ["KERNEL"]).resolve()
models=json.loads(gzip.decompress((WORKER/"census-indexed/rank-6-witnesses.json.gz").read_bytes()))["models"]
assert len(models)==4823 and sha256(("".join(" ".join(map(str,r))+"\n" for r in models)).encode()).hexdigest()=="cf814911a15260bce41376590517ddd7a379009ebb065825a996f18db4adc5b1"
hints=(HERE/"rank-six-selectors.bin").read_bytes()
assert len(hints)==len(models) and sha256(hints).hexdigest()=="e085d0fa21373697c3ef8bde48054930b3be4111734e2208d6dae02e1428186e"
receipt={}
def compile_name(name): 
    result=compile_lean(kernel,OUT,OUT,name)
    receipt[name]=result
    print(name, result["audits"],flush=True)
def visit(name):
    if name in receipt: return
    path=next(q/(name+".lean") for q in [HERE,CORE,WORKER] if (q/(name+".lean")).is_file())
    src=path.read_bytes()
    for dep in re.findall(rb"(?m)^import (E19\w+)\s*$",src): visit(dep.decode())
    (OUT/(name+".lean")).write_bytes(src)
    compile_name(name)
def generate(name,lines):
    (OUT/(name+".lean")).write_text("\n".join(lines)+"\n")
    compile_name(name)
def balanced(names):
    if len(names)==1: return names[0]+".rows",names[0]+".checked"
    s=len(names)//2
    a,ha=balanced(names[:s]); b,hb=balanced(names[s:])
    return "("+a+" ++ "+b+")","(E19GreedySelectors.append "+ha+" "+hb+")"
def join(name,names):
    rs,p=balanced(names)
    generate(name,["import E19GreedySelectors",*["import "+m for m in names],"namespace "+name,
                   "def rows := "+rs,"theorem checked : E19GreedySelectors.Valid rows := "+p,
                   "end "+name,"#print axioms "+name+".checked"])
visit("E19GreedySelectors")
phase=sys.argv[1]
if phase=="shard":
    index=int(sys.argv[2])
    assert index in range(8)
    pages=(len(models)+31)//32; lo=pages*index//8; hi=pages*(index+1)//8
    names=[]
    for p in range(lo,hi):
        start=32*p
        rows=models[start:start+32]
        selector=sum(v<<(6*j) for j,v in enumerate(hints[start:start+32]))
        name=f"E19HexSixPage{p}"
        values="["+",".join("["+",".join(map(str,r))+"]" for r in rows)+"]"
        generate(name,["import E19GreedySelectors","namespace "+name,"def rows : List (List Nat) := "+values,
                  "set_option maxRecDepth 120000 in","set_option maxHeartbeats 0 in",
                  f"theorem checked : E19GreedySelectors.Valid rows := E19GreedySelectors.valid (tape := 0x{selector:x}) (by decide +kernel)",
                  "end "+name,"#print axioms "+name+".checked"])
        names.append(name)
    join(f"E19HexSixShard{index}",names)
    (OUT/"receipt.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"pages":[lo,hi],"modules":receipt},indent=2)+"\n")
elif phase=="join":
    end=0
    for i in range(8):
        folder=Path("bundles")/str(i); report=json.loads((folder/"receipt.json").read_bytes())
        assert report["commit"]==os.environ["GITHUB_SHA"] and report["pages"][0]==end
        end=report["pages"][1]
        for name,r in report["modules"].items():
            for ext,field in [(".lean","source_sha256"),(".olean","olean_sha256")]:
                src=folder/(name+ext)
                assert sha256(src.read_bytes()).hexdigest()==r[field]
                if not (OUT/src.name).exists():shutil.copyfile(src,OUT/src.name)
    assert end==151
    join("E19AllSixPhysical",[f"E19HexSixShard{i}" for i in range(8)])
    (OUT/"whole.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"version":subprocess.check_output([str(kernel),"--version"],text=True).strip(),
        "models":4823,"physical_assignments":285357,"intersecting_pairs":2721128,"theorem":receipt["E19AllSixPhysical"]},indent=2)+"\n")
else: raise ValueError(phase)
