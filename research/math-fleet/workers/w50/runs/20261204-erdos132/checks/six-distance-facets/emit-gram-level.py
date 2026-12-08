"""Translate pinned mixed-Gram JSONL into Lean kernel decisions using W50's checked calculus.

The code streams the reported five/six/seven levels. --begin and --end select
zero-based file rows for reproducible distributed verification. The output is
a separate Lean module per small contiguous batch.
"""
from argparse import ArgumentParser
from hashlib import file_digest, sha256
from itertools import islice
from math import prod
from pathlib import Path
import gzip
import json

PINS = {
    "level5.jsonl": "d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a",
    "level6.jsonl.gz": "64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab",
    "level7.jsonl.gz": "c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3",
}
PRIMES=(2,3,5,7,11,13)
def literal(record):
    n,word,scale=record["n"],record["pattern"],record["scale"]
    k=max(word)+1
    assert 4<=n<=7 and len(word)==n*(n-1)//2 and set(word)==set(range(k)) and k<=6 and scale!=0
    packed=sum(d<<(3*j) for j,d in enumerate(word))
    fs=[]
    for colors,e in record["product"]:
        assert e>0 and len(colors) in (1,2) and len(colors)==len(set(colors))
        assert all(0<=c<k for c in colors)
        fs += [f"({colors[0]}, {0 if len(colors)==1 else 1+colors[1]})"]*e
    terms=[]
    for b,rows,cols,poly in record["terms"]:
        assert 0<=b<n and all(len(t)==3 and len(set(t))==3 and all(0<=i<n and i!=b for i in t) for t in (rows,cols))
        code=sum(i<<(4*j) for j,i in enumerate((b,*rows,*cols)))
        weights=[]
        for coefficient,powers in poly:
            assert type(coefficient) is int and len(powers)==k and all(type(e) is int and e>=0 for e in powers)
            monomial=prod(q**e for q,e in zip(PRIMES,powers))
            weights.append(f"({monomial}, {coefficient})")
        terms.append(f"(0x{code:x}, [{', '.join(weights)}])")
    return (f"({n}, {k}, {{ word := 0x{packed:x}, scale := {scale}, "
            f"factors := [{', '.join(fs)}], terms := [{', '.join(terms)}] }})")

def emit(records,level,start,out,reflexivity=False):
    name=f"GramLevel{level}Rows{start:06}" + ("Rfl" if reflexivity else "")
    proof = "rfl" if reflexivity else "by decide +kernel"
    lines=["import ReflectedGramCore","","namespace Erdos132.SixColourFacets."+name,
           "open Erdos132.ReflectedPattern","","set_option maxHeartbeats 0","set_option maxRecDepth 150000","",
           "def rows : List (Nat × Nat × Certificate) := ["+",\n  ".join(map(literal,records))+"]","",
           "theorem all_checked : rows.all (fun s => checked s.1 s.2.1 s.2.2) = true := "+proof,
           "","end Erdos132.SixColourFacets."+name,"#print axioms Erdos132.SixColourFacets."+name+".all_checked",""]
    data="\n".join(lines).encode()
    (out/(name+".lean")).write_bytes(data)
    return dict(module=name,first=start,rows=len(records),sha256=sha256(data).hexdigest())

def main():
    p=ArgumentParser()
    p.add_argument("asset",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--begin",type=int,default=0)
    p.add_argument("--end",type=int)
    p.add_argument("--batch",type=int,default=8)
    p.add_argument("--rfl",action="store_true",help="use direct kernel definitional equality")
    a=p.parse_args()
    assert 0<=a.begin and a.batch>0 and (a.end is None or a.begin<=a.end)
    with a.asset.open("rb") as f:
        assert file_digest(f,"sha256").hexdigest()==PINS[a.asset.name]
    a.output.mkdir(exist_ok=True,parents=True)
    level=int(a.asset.name[5]);start=a.begin;manifest=[]
    opener=gzip.open if a.asset.suffix==".gz" else open
    with opener(a.asset,"rt") as stream:
        rows=map(json.loads,islice(stream,a.begin,a.end))
        while chunk:=list(islice(rows,a.batch)):
            manifest.append(emit(chunk,level,start,a.output,a.rfl));start+=len(chunk)
    if a.end is not None: assert start==a.end
    print(json.dumps({"asset":a.asset.name,"asset_sha256":PINS[a.asset.name],"begin":a.begin,"end":start,"modules":manifest},indent=2))

if __name__=="__main__":
    main()
