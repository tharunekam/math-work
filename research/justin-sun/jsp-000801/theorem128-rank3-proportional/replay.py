#!/usr/bin/env python3
"""Generalize the exact rank-three quotient test to proportional odd triples.

Run from any directory. The three reference implementations are the immutable
PR135 sources in the sibling theorem128-rank3-triple directory.
For each family, compare independent scalar and tuple inventories, graph
triangles, forbidden triangles, and feasible 32-set verdicts.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile

BASE = 65536
ROOT = Path(__file__).resolve().parent.parent / "theorem128-rank3-triple"
SOURCE_HASHES = {
    "triple_rank3.cpp": "f790159811994d428d3b2423bb97d1b54106d561fdd6e4b868d9990c5be13ff3",
    "triple_hyper.cpp": "9a5bf25a0e191934bdc770ffc447b27485eda35dfbcd2292e0147bdd2ceda984",
    "verify_triple_rank3.cpp": "0d7593dfd0741a36685884bdbc6d5db7c7960141699ecca02b75a193231265c8",
}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def replace(s, old, new):
    assert s.count(old) == 1, (old, s.count(old))
    return s.replace(old, new)

def short_kernel_rank_two(w):
    rows = [r for r in itertools.product(range(-3,4), repeat=3)
            if any(r) and sum(a*b for a,b in zip(r,w)) == 0]
    return any(any(r[i]*s[j] != r[j]*s[i] for i,j in ((0,1),(0,2),(1,2)))
               for r in rows for s in rows)

def inventory():
    # A rank-two short kernel on three coordinates has a primitive
    # null vector given by a cross product, with coordinates <=18.
    return [w for w in itertools.combinations(range(1,19,2),3)
            if math.gcd(*w)==1
            and not any(sum(a*b for a,b in zip(r,w))==0
                        for r in itertools.product((-1,0,1),repeat=3) if any(r))
            and short_kernel_rank_two(w)]

def sources(w):
    a,b,c=w
    s={}
    for name,h in SOURCE_HASHES.items():
        raw=(ROOT/name).read_bytes()
        if h: assert digest(raw)==h
        s[name]=raw.decode()
    x=s["triple_rank3.cpp"]
    x=replace(x,"c[0]+3*c[1]+5*c[2]",f"{a}*c[0]+{b}*c[1]+{c}*c[2]")
    x=replace(x,"{b[0],3*b[0],5*b[0],b[1],b[2],b[3]}",f"{{{a}*b[0],{b}*b[0],{c}*b[0],b[1],b[2],b[3]}}")
    x=x.replace("4096",str(BASE))
    s["triple_rank3.cpp"]=x
    s["triple_hyper.cpp"]=s["triple_hyper.cpp"].replace("4096",str(BASE))
    x=s["verify_triple_rank3.cpp"]
    x=replace(x,"x[0]+3*x[1]+5*x[2]",f"{a}*x[0]+{b}*x[1]+{c}*x[2]")
    x=replace(x,"avalues.insert(x+3*y+5*z);assert(avalues.size()==55&&*avalues.begin()==-27&&*avalues.rbegin()==27);",f"avalues.insert({a}*x+{b}*y+{c}*z);")
    assert x.count("for(int a=-27;a<=27;a++)")==2
    x=x.replace("for(int a=-27;a<=27;a++)","for(int a:avalues)")
    x=replace(x,"assert(!hit);excluded++;","if(!hit)excluded++;")
    x=replace(x,'<<" hit=0\\n";','<<" hit="<<hit<<\'\\n\';')
    x=replace(x,"assert(rows.size()==209&&degenerate==15&&excluded==194);","")
    s["verify_triple_rank3.cpp"]=x
    return s

PAT=re.compile(r"^(\d+ \d+ \d+ \d+ \d+) v=(\d+) triples=(\d+) forbidden=(\d+).* nodes=(\d+) hit=([01])(?: witness=.*)?$")
def read(raw):
    result={}
    for line in raw.decode().splitlines():
        if line.startswith("rows="): continue
        m=PAT.fullmatch(line)
        assert m, line
        key=tuple(map(int,m[1].split()))
        assert key not in result
        result[key]=tuple(map(int,(m[2],m[3],m[4],m[6])))
    return result

def run(w):
    assert w in inventory(),w
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)
        s=sources(w)
        for n,x in s.items(): (p/n).write_text(x)
        outs={}
        logs={}
        for name,stem in (("triple_hyper.cpp","hyper"),("verify_triple_rank3.cpp","verify")):
            subprocess.run([os.environ.get("CXX","g++"),"-O3","-std=c++20",name,"-o",stem],cwd=p,check=True)
            proc=subprocess.run([str(p/stem)],cwd=p,check=True,capture_output=True)
            outs[stem]=proc.stdout
            logs[stem]=proc.stderr.decode().strip()
        x,y=map(read,(outs["hyper"],outs["verify"]))
        assert x==y
        summary=re.search(r"rows=(\d+) degenerate=(\d+) excluded=(\d+) survivors=(\d+)",logs["hyper"])
        assert summary
        rows,deg,excluded,surv=map(int,summary.groups())
        assert rows==deg+len(x) and excluded+surv==len(x)
        assert surv==sum(v[3] for v in x.values())
        assert outs["verify"].decode().splitlines()[-1]==f"rows={rows} degenerate={deg} excluded={excluded}"
        return dict(weights=w,rows=rows,degenerate=deg,excluded=excluded,survivors=surv,
                    pair_compatible_triples=sum(v[1] for v in x.values()),
                    forbidden_triples=sum(v[2] for v in x.values()),
                    survivor_patterns=[k for k,v in x.items() if v[3]],
                    source_sha256={n:digest(x.encode()) for n,x in s.items()},
                    output_sha256={k:digest(v) for k,v in outs.items()})

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--weights",nargs=3,type=int,action="append")
    parser.add_argument("--inventory",action="store_true")
    args=parser.parse_args()
    if args.inventory:
        print(json.dumps(inventory()))
    else:
        for w in map(tuple,args.weights or inventory()):
            print(json.dumps(run(w),sort_keys=True),flush=True)
