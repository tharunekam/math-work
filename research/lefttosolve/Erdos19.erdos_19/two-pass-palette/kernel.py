"""Compile the pinned Lean core, verify the packed pages, and join all shard proofs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = Path("research/lefttosolve/Erdos19.erdos_19")
DEPS = Path("deps")
STAGE = Path("part")
WORKER = Path("worker/research/math-fleet/workers/w9061618/research")
CHECKER = Path("checker") / ROOT / "complete-palette-verification/complete-palette.py"
COMPILE = runpy.run_path(str(CHECKER))["compile_module"]
KERNEL = Path(os.environ["KERNEL"]).resolve()
PHYSICAL = json.loads((HERE / "original-receipt.json").read_bytes())
SHARDS = 16

def compile_at(stage, name):
    start = monotonic()
    record = COMPILE(KERNEL, stage, DEPS, name)
    record["seconds"] = round(monotonic()-start,3)
    print(name, record["seconds"], record["audits"], flush=True)
    return record

def prepare():
    DEPS.mkdir()
    done = {}
    def visit(name):
        if name in done: return
        path = HERE / (name+".lean")
        if not path.exists(): path = WORKER / (name+".lean")
        source = path.read_bytes()
        for dep in re.findall(rb"(?m)^import (E19\w+)\s*$", source):
            visit(dep.decode())
        if re.search(rb"\b(?:sorry|sorryAx|admit|axiom|native_decide)\b",source): raise ValueError(name)
        (DEPS / (name+".lean")).write_bytes(source)
        done[name] = compile_at(DEPS,name)
    visit("E19GreedyFrontCatalog")
    samples = json.loads((HERE / "samples.json").read_bytes())
    body = ["import E19TwoPassGreedy","namespace E19TwoPassExamples"]
    for i,s in enumerate(samples):
        rows = json.dumps(s["rows"],separators=(",",":"))
        body += ["set_option maxRecDepth 120000 in","set_option maxHeartbeats 0 in",
                 f"theorem exact{i} : E19TwoPassGreedy.generate (E19TwoPassGreedy.ordered {rows}) =",
                 f"    some {s['code']} := by decide +kernel"]
    name = "E19TwoPassExamples"
    body += ["end "+name, *[f"#print axioms {name}.exact{i}" for i in range(len(samples))]]
    (DEPS / (name+".lean")).write_text("\n".join(body)+"\n")
    done[name] = compile_at(DEPS,name)
    (DEPS/"initial.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],
        "toolchain":subprocess.check_output([str(KERNEL),"--version"],text=True).strip(),"modules":done},indent=2)+"\n")

def pages():
    result=[]
    for rank in range(6,12):
        path=HERE/"packets"/f"rank-{rank}.hex"
        data=path.read_bytes()
        assert sha256(data).hexdigest()==PHYSICAL["packets"][str(rank)]["sha256"]
        for i,line in enumerate(data.decode("ascii").splitlines()):
            count,word=line.split()
            result.append((rank,i,int(count),word))
    return result

def merge_terms(names):
    if len(names)==1: return names[0]+".rows", names[0]+".checked"
    half=len(names)//2
    a,ha=merge_terms(names[:half])
    b,hb=merge_terms(names[half:])
    return f"({a} ++ {b})",f"(E19GreedyFrontCatalog.append {ha} {hb})"

def join(stage,name,children):
    rows,proof=merge_terms(children)
    text=["import E19GreedyFrontCatalog", *["import "+child for child in children],
          "namespace "+name,"def rows : List (List Nat) := "+rows,
          "theorem checked : E19GreedyFrontCatalog.Verified rows := "+proof,
          "theorem covers : ∀ r ∈ rows, E19PaletteDecision.Covered r := E19GreedyFrontCatalog.covered checked",
          "end "+name,"#print axioms "+name+".checked","#print axioms "+name+".covers"]
    (stage/(name+".lean")).write_text("\n".join(text)+"\n")
    return compile_at(stage,name)

def shard(index):
    STAGE.mkdir()
    all_pages=pages()
    lower=len(all_pages)*index//SHARDS
    upper=len(all_pages)*(index+1)//SHARDS
    records, children, count=[],[],0
    for rank,page,model_count,word in all_pages[lower:upper]:
        name=f"E19GreedyRank{rank}Page{page}"
        text=["import E19GreedyFrontCatalog","namespace "+name,
              f"def rows : List (List Nat) := E19GreedyFrontCatalog.decode {rank} {model_count} 0x{word} []",
              "set_option maxRecDepth 120000 in","set_option maxHeartbeats 0 in",
              "theorem checked : E19GreedyFrontCatalog.Verified rows :=",
              "  E19GreedyFrontCatalog.of_all (by decide +kernel)",
              "end "+name,"#print axioms "+name+".checked"]
        (STAGE/(name+".lean")).write_text("\n".join(text)+"\n")
        records.append(compile_at(STAGE,name))
        children.append(name)
        count+=model_count
    records.append(join(STAGE,"E19GreedyShard"+str(index),children))
    (STAGE/"shard.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"index":index,
         "lower":lower,"upper":upper,"geometry_count":count,"modules":records},indent=2)+"\n")

def final():
    STAGE.mkdir()
    expected=pages()
    end=count=0
    for i in range(SHARDS):
        root=Path("bundles")/str(i)
        result=json.loads((root/"shard.json").read_bytes())
        assert result["commit"]==os.environ["GITHUB_SHA"] and result["index"]==i and result["lower"]==end
        end=result["upper"]
        count+=result["geometry_count"]
        for row in result["modules"]:
            name=row["module"]
            for ext,field in [(".olean","olean_sha256"),(".lean","source_sha256")]:
                file=root/(name+ext)
                assert sha256(file.read_bytes()).hexdigest()==row[field]
                shutil.copyfile(file,STAGE/file.name)
    assert end==len(expected)==560 and count==8931
    result=join(STAGE,"E19AllGreedyPalettes",["E19GreedyShard"+str(i) for i in range(SHARDS)])
    (STAGE/"final.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"geometries":count,
        "pages":end,"compiler":subprocess.check_output([str(KERNEL),"--version"],text=True).strip(),
        "verified":result},indent=2)+"\n")

def standalone():
    STAGE.mkdir()
    source = HERE / "E19OriginalHardPalette.lean"
    rendered = runpy.run_path(str(HERE/"render.py"))["render"](HERE/"packets").encode("utf-8")
    assert source.read_bytes() == rendered
    shutil.copyfile(source, STAGE/source.name)
    result = compile_at(STAGE, "E19OriginalHardPalette")
    (STAGE/"single-file.json").write_text(json.dumps({"commit": os.environ["GITHUB_SHA"],
        "pages":560,"geometries":8931,"source_bytes":len(rendered),"module":result},indent=2)+"\n")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("phase",choices=["prepare","shard","final","standalone"])
    parser.add_argument("--index",type=int)
    args=parser.parse_args()
    if args.phase=="prepare": prepare()
    elif args.phase=="shard":
        assert args.index in range(SHARDS)
        shard(args.index)
    elif args.phase=="standalone": standalone()
    else: final()
