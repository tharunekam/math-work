"""Compile disjoint subtrees of the 25-prime search and assemble their exact top-level proof."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

ROOT=Path.cwd()
SOURCE=ROOT/"worker"/"research/math-fleet/workers/w9061635/verification/record-upper-bounds"
DEGREE=int(os.environ.get("WILSON_SUPPORT_SIZE","25"))
if DEGREE not in {25,26}: raise ValueError("unsupported proof degree")
TOTAL={25:206145096,26:7574153}[DEGREE]
PREFIX=f"Wilson{DEGREE}"
CORE=PREFIX+"NumericCore"
HERE=ROOT/f"level{DEGREE}-native"
TREE=json.loads((SOURCE/f"level{DEGREE}"/"frontier.json").read_bytes())
KERNEL="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCE_COMMIT=os.environ["MATH_SOURCE_PIN"]
ALLOWED={"propext","Classical.choice","Quot.sound"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path,data):
    path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
def run(cmd,where=ROOT):
    return subprocess.check_output(cmd,cwd=where,text=True).strip()
def audit(name,text):
    if "'"+name+"' does not depend on any axioms" in text: return []
    found=re.search(re.escape("'"+name+"'")+r" depends on axioms: \[([^]]*)\]",text)
    assert found and "sorryAx" not in text,(name,text)
    axioms=[v.strip() for v in found.group(1).split(",") if v.strip()]
    assert set(axioms)<=ALLOWED
    return axioms
def check(name, extras=(), limit=2500):
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[HERE,*extras])),LEAN_NUM_THREADS="1")
    version=run(["lean","--version"])
    assert KERNEL in version
    path=HERE/(name+".lean")
    cmd=["lean","-j1","-DElab.async=false",f"-M{limit}","-DwarningAsError=true",
         "-o",name+".olean",name+".lean"]
    t=time.monotonic()
    proc=subprocess.run(cmd,cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    text=proc.stdout.decode("utf-8",errors="replace")
    (HERE/(name+".log")).write_bytes(proc.stdout)
    row={"name":name,"source_sha256":sha(path),"lean":version,"command":cmd,
         "seconds":round(time.monotonic()-t,3),"exit":proc.returncode,"stdout":text}
    if proc.returncode==0:
        obj=HERE/(name+".olean")
        assert obj.stat().st_size>128 and obj.read_bytes()[:6]==b"olean"+bytes([2])
        row["object_sha256"]=sha(obj)
    save(HERE/(name+".json"),row)
    print(name,proc.returncode,row["seconds"],text[-500:],flush=True)
    if proc.returncode: raise RuntimeError(name)
    return row

def emit(name,imports,lines):
    body="prelude\n"+"".join("import "+v+"\n" for v in sorted(set(imports)))+"\nnamespace "+PREFIX+"Proofs\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"+"\n".join(lines)+"\nend "+PREFIX+"Proofs\n"
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b",body)
    (HERE/(name+".lean")).write_text(body,encoding="utf-8",newline="\n")
def tile_modules(row,executable):
    tile=row["id"]
    name=f"WL{DEGREE}T{tile:03d}"
    text=run([*executable,str(row["i"]),str(row["k"]),row["a"],str(row["weight"]),"3400"])
    nodes=[tuple(map(int,line.split())) for line in text.splitlines()]
    assert all(n[0]==i for i,n in enumerate(nodes))
    assert nodes[-1][1:5]==(row["i"],row["k"],int(row["a"]),row["weight"])
    (HERE/(name+"-nodes.tsv")).write_text(text+"\n")
    leaves=[t for t in nodes if t[5]<0]
    joins=[t for t in nodes if t[5]>=0]
    assert sum(t[4] for t in leaves)==row["weight"] and len(leaves)==len(joins)+1
    grouped=[]; block=[]; weight=0
    for t in leaves:
        if block and (weight+t[4]>70000 or len(block)>=120):
            grouped.append(block);block=[];weight=0
        block.append(t);weight+=t[4]
    if block: grouped.append(block)
    members={}; lmods=[]; jmods=[]
    def term(n): return f"t{tile}c{n}"
    def sig(n,i,k,a): return f"theorem {term(n)} : {PREFIX}ModularSearch.holds {i} {k} {a} := "
    for j,block in enumerate(grouped):
        mod=f"{name}L{j:03d}"
        lines=[]
        for n,i,k,a,w,left,right,p in block:
            lines.append(sig(n,i,k,a)+"by decide +kernel");members[n]=mod
        emit(mod,[CORE],lines)
        lmods.append(mod)
    for j in range(0,len(joins),120):
        mod=f"{name}J{j//120:03d}"; deps={CORE};lines=[]
        for n,i,k,a,w,left,right,p in joins[j:j+120]:
            assert left<n and right<n and nodes[left][1:4]==(i+1,k-1,a*p) and nodes[right][1:4]==(i+1,k,a)
            assert nodes[left][4]+nodes[right][4]==w
            deps.update([members[left],members[right]])
            lines.append(sig(n,i,k,a)+f"{PREFIX}ModularSearch.branches {i} {k-1} {a} {p} rfl {term(left)} {term(right)}")
            members[n]=mod
        deps.discard(mod);emit(mod,deps,lines);jmods.append(mod)
    n,i,k,a,w,_,_,_=nodes[-1]
    endpoint=name+"Closed"
    emit(endpoint,[members[n]],[f"theorem tile{tile} : {PREFIX}ModularSearch.holds {i} {k} {a} := {term(n)}",
                               f"#print axioms tile{tile}"])
    return {"tile":tile,"weight":w,"leaf_count":len(leaves),"join_count":len(joins),
            "leaves":lmods,"joins":jmods,"endpoint":endpoint}

def collect(name,path=HERE):
    row=json.loads((path/(name+".json")).read_bytes())
    assert row["exit"]==0 and row["name"]==name and KERNEL in row["lean"]
    assert row["source_sha256"]==sha(path/(name+".lean")) and row["object_sha256"]==sha(path/(name+".olean"))
    return row
def lane(index):
    HERE.mkdir(exist_ok=True)
    shutil.copyfile(SOURCE/(CORE+".lean"),HERE/(CORE+".lean"))
    check(CORE)
    if DEGREE==25:
        binary=ROOT/"split-wilson-tile"
        subprocess.run(["clang++","-std=c++17","-O3",str(SOURCE/"level25/split_tile.cpp"),"-o",str(binary)],check=True)
        executable=[str(binary)]
    else:
        executable=["node",str(SOURCE/"level26/split_tile.cjs")]
    group=TREE["groups"][index]
    assert group["id"]==index
    tiles=[tile_modules(TREE["nodes"][i],executable) for i in group["roots"]]
    leaves=[m for t in tiles for m in t["leaves"]]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for _ in pool.map(check,leaves): pass
    def join(t):
        for mod in t["joins"]+[t["endpoint"]]: check(mod)
        row=collect(t["endpoint"])
        t["axioms"]=audit(PREFIX+"Proofs.tile"+str(t["tile"]),row["stdout"])
    with ThreadPoolExecutor(max_workers=3) as pool:
        for _ in pool.map(join,tiles): pass
    weight=sum(t["weight"] for t in tiles)
    assert weight==group["weight"]
    modules=[CORE]+[m for t in tiles for m in [*t["leaves"],*t["joins"],t["endpoint"]]]
    save(HERE/"lane.json",{"lane":index,"weight":weight,"source":SOURCE_COMMIT,"tiles":tiles,
                           "modules":[collect(m) for m in modules]})
    print("KERNEL LANE COMPLETE",index,weight,len(modules),flush=True)

def combine(archives):
    HERE.mkdir(exist_ok=True)
    extras=[];tiles={}
    names=set();weight=0
    for i,group in enumerate(TREE["groups"]):
        path=archives/f"wilson{DEGREE}-lane-{i}"
        lane_data=json.loads((path/"lane.json").read_bytes())
        assert lane_data["source"]==SOURCE_COMMIT and lane_data["lane"]==i and lane_data["weight"]==group["weight"]
        assert [t["tile"] for t in lane_data["tiles"]]==group["roots"]
        for r in lane_data["modules"]:
            name=r["name"];assert collect(name,path)==r
            if name==CORE:
                assert r["source_sha256"]==sha(SOURCE/(CORE+".lean"))
            else:
                assert name not in names;names.add(name)
        extras.append(path)
        for t in lane_data["tiles"]:
            assert t["weight"]==TREE["nodes"][t["tile"]]["weight"]
            tiles[t["tile"]]=t["endpoint"];weight+=t["weight"]
    assert weight==TREE["total"]==TOTAL and len(tiles)==len([r for r in TREE["nodes"] if "left" not in r])
    ps=[n for n in range(2,TREE["prime_limit"]+1) if all(n%d for d in range(2,int(n**.5)+1))]
    assert len(ps)==TREE["primes"]
    lines=[];imports=set(tiles.values());imports.add(CORE)
    for row in reversed(TREE["nodes"]):
        n,i,k,a=row["id"],row["i"],row["k"],int(row["a"])
        if n in tiles: body="tile"+str(n)
        else:
            x,y=row["left"],row["right"]
            left,right=TREE["nodes"][x],TREE["nodes"][y]
            assert (left["i"],left["k"],int(left["a"]))==(i+1,k-1,a*ps[i])
            assert (right["i"],right["k"],int(right["a"]))==(i+1,k,a)
            body=f"{PREFIX}ModularSearch.branches {i} {k-1} {a} {ps[i]} rfl outer{x} outer{y}"
        lines.append(f"theorem outer{n} : {PREFIX}ModularSearch.holds {i} {k} {a} := "+body)
    lines.extend([f"theorem complete : {PREFIX}Core.reject {PREFIX}Core.cap {PREFIX}Core.allowed {DEGREE} 1 = true :=",
                 f"  {PREFIX}ModularSearch.sound _ _ _ _ outer0","#print axioms complete"])
    emit(PREFIX+"Complete",imports,lines)
    last=check(PREFIX+"Complete",extras,5000)
    axioms=audit(PREFIX+"Proofs.complete",last["stdout"])
    save(HERE/"complete.json",{"source":SOURCE_COMMIT,"lanes":len(extras),"weight":weight,"tiles":len(tiles),
          "distinct_generated_modules":len(names),"numeric_axioms":axioms,"root_receipt":last})
    (HERE/"paths.txt").write_text(os.pathsep.join(map(str,[HERE,*extras])))
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lane",type=int)
    parser.add_argument("--combine",type=Path)
    args=parser.parse_args()
    if (args.lane is None)==(args.combine is None):parser.error("choose one operation")
    if args.combine is None:lane(args.lane)
    else:combine(args.combine.resolve())
