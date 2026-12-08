"""Emit a Lean identity as separate kernel decisions for its minors and suffix sums.

This version uses the same ReflectedPattern.checked as the batched generator.
Cutting the calculation after each minor and addition bounds its peak lifetime.
The evaluated polynomial literals are all rechecked by Lean.
"""
from argparse import ArgumentParser
from hashlib import file_digest
from itertools import islice
from math import prod
from pathlib import Path
import gzip
import json
import runpy

here=Path(__file__).resolve().parent
common=runpy.run_path(str(here/"emit-gram-level.py"))
def plus(p,q):
    out=dict(p)
    for k,v in q.items():
        out[k]=out.get(k,0)+v
        if out[k]==0:del out[k]
    return out
def neg(p):return {k:-v for k,v in p.items()}
def sub(p,q):return plus(p,neg(q))
def times(p,q):
    result={}
    for k,c in p.items():
        for h,d in q.items():
            key=k*h;result[key]=result.get(key,0)+c*d
            if result[key]==0:del result[key]
    return result
def leanpoly(p):return "["+", ".join(f"({k}, {v})" for k,v in sorted(p.items()))+"]"
def make(r,level,ix):
    n=r["n"];word=r["pattern"];k=max(word)+1
    packed=sum(c<<(3*i) for i,c in enumerate(word))
    primes=common["PRIMES"]
    lookup={}
    for i in range(n):
        for j in range(i+1,n):
            lookup[i,j]=primes[word[len(lookup)]]
    def entry(i,j):return {} if i==j else {lookup[min(i,j),max(i,j)]:1}
    def minor(b,rows,cols):
        e=[[sub(plus(entry(b,t),entry(b,u)),entry(t,u)) for u in cols] for t in rows]
        a,b,c=e[0];d,o,f=e[1];g,h,i=e[2]
        return plus(sub(times(a,sub(times(o,i),times(f,h))),times(b,sub(times(d,i),times(f,g)))),
                    times(c,sub(times(d,h),times(o,g))))
    terms=[]
    for b,rows,cols,raw in r["terms"]:
        weights={}
        for c,exps in raw:
            h=prod(q**t for q,t in zip(primes,exps))
            assert h not in weights and c
            weights[h]=c
        idx=sum(v<<(4*j) for j,v in enumerate([b,*rows,*cols]))
        terms.append((idx,weights,minor(b,rows,cols)))
    name=f"GramLevel{level}Row{ix:06}Steps"
    out=["import ReflectedGramCore","",f"namespace Erdos132.SixColourFacets.{name}","open Erdos132.ReflectedSparse Erdos132.ReflectedPattern",
         "set_option maxHeartbeats 0","set_option maxRecDepth 150000","",f"private abbrev tbl := table {n} {k} 0x{packed:x}",""]
    for j,(ix,_,val) in enumerate(terms):
        out += [f"private theorem minor_{j} : minor tbl 0x{ix:x} = {leanpoly(val)} := by decide +kernel"]
    l=len(terms);out+=["",f"private def tail_{l} : List WeightedMinor := []",f"private theorem value_{l} : sumTerms tbl tail_{l} = [] := rfl"]
    total={}
    for j in reversed(range(l)):
        ix,w,v=terms[j];total=plus(times(w,v),total)
        out += [f"private def tail_{j} : List WeightedMinor := (0x{ix:x}, {leanpoly(w)}) :: tail_{j+1}",
                f"private theorem value_{j} : sumTerms tbl tail_{j} = {leanpoly(total)} := by",
                f"  change add (mul {leanpoly(w)} (minor tbl 0x{ix:x})) (sumTerms tbl tail_{j+1}) = _",
                f"  rw [minor_{j}, value_{j+1}] <;> decide +kernel"]
    fs=[]
    for labels,e in r["product"]:fs.extend([f"({labels[0]}, {0 if len(labels)==1 else 1+labels[1]})"]*e)
    out+=["",f"def cert : Certificate := {{word := 0x{packed:x}, scale := {r['scale']}, factors := [{', '.join(fs)}], terms := tail_0}}",
          f"theorem all_checked : checked {n} {k} cert = true := by",
          f"  change (factorsValid {k} cert && isZero (sub (mul (constant {r['scale']}) (product primeKey cert.factors)) (sumTerms tbl tail_0))) = true",
          "  rw [value_0] <;> decide +kernel","",f"end Erdos132.SixColourFacets.{name}",f"#print axioms Erdos132.SixColourFacets.{name}.all_checked",""]
    return name,"\n".join(out)

if __name__=="__main__":
    parser=ArgumentParser();parser.add_argument("source",type=Path);parser.add_argument("row",type=int);parser.add_argument("out",type=Path)
    a=parser.parse_args()
    with a.source.open("rb") as f:assert file_digest(f,"sha256").hexdigest()==common["PINS"][a.source.name]
    op=gzip.open if a.source.suffix==".gz" else open
    with op(a.source,"rt") as f:r=json.loads(next(islice(f,a.row,None)))
    name,src=make(r,int(a.source.name[5]),a.row);a.out.mkdir(exist_ok=True,parents=True)
    (a.out/(name+".lean")).write_text(src)
