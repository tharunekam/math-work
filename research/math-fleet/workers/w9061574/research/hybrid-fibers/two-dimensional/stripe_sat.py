#!/usr/bin/env python3
"""DIMACS generator and total model replay for the 45-hole, three-section stripe."""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd,isqrt
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent

def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def get_data(free_old):
    d=json.loads((HERE/"stripe-1680-base.json").read_text())
    base,step,n=d["base_period"],d["vertical_step"],d["lift"]
    assert (base,step,n)==(5040,1680,15)
    assert len(d["old"])==31 and len(d["fresh"])==29
    def valid(p,e,a,b,g):
        assert prime(p) and pow(g,e,p)==1 and pow(g,a,p)==2 and pow(g,b,p)==3
    for p,e,a,b,c,g in d["old"]:
        valid(p,e,a,b,g);assert base%e==0
    for p,e,a,b,g in d["fresh"]:
        valid(p,e,a,b,g);assert (n*base)%e==0 and base%e
    assert len({r[0] for r in d["old"]+d["fresh"]})==60
    holes=[[k,l] for l in range(0,base,step) for k in range(base)
           if not any((a*k+b*l-c)%e==0 for p,e,a,b,c,g in d["old"])]
    assert holes==d["holes"] and len(holes)==45
    if free_old:
        selected=[r for r in d["old"] if r[0] in free_old]
        assert {r[0] for r in selected}==free_old,"unknown old prime"
        d["old"]=[r for r in d["old"] if r[0] not in free_old]
        d["fresh"] += [[p,e,a,b,g] for p,e,a,b,c,g in selected]
        holes=[[k,l] for l in range(0,base,step) for k in range(base)
               if not any((a*k+b*l-c)%e==0 for p,e,a,b,c,g in d["old"])]
    pts=[(k+base*u,l+base*v) for k,l in holes for u in range(n) for v in range(n)]
    return d,pts

def encode(d,pts,symmetry):
    domains=[]; used=set(); directions=defaultdict(list); top=0
    # For each q we can normalize at most two independent affine directions
    # by translating all u,v in F_q². q=3 and q=5 translations are independent.
    for p,e,a,b,g in d["fresh"]:
        h=gcd(e,d["base_period"]);q=e//h; fixed=False
        if symmetry and q in (3,5):
            prior=directions[q]
            if not prior or len(prior)==1 and (a*prior[0][1]-b*prior[0][0])%q:
                prior.append((a%q,b%q));fixed=True
        allowed=sorted({(a*k+b*l)%e for k,l in pts})
        if fixed: allowed=[c for c in allowed if c<h]
        mapping={}
        for c in allowed: top+=1;mapping[c]=top
        assert mapping
        domains.append(mapping)
    clauses=[]
    for mapping in domains:
        xs=list(mapping.values());clauses.append(tuple(xs))
        if len(xs)==1:continue
        prev=None
        for i,x in enumerate(xs):
            if i<len(xs)-1:
                top+=1;s=top;clauses.append((-x,s))
                if prev is not None:clauses.extend(((-prev,s),(-x,-prev)))
                prev=s
            else: clauses.append((-x,-prev))
    point_clauses=set()
    for k,l in pts:
        hits=tuple(mapping[(a*k+b*l)%e] for mapping,(p,e,a,b,g) in zip(domains,d["fresh"])
                   if (a*k+b*l)%e in mapping)
        assert hits
        point_clauses.add(hits)
    clauses.extend(sorted(point_clauses))
    return top,domains,clauses,len(point_clauses)

def main():
    arg=ArgumentParser()
    arg.add_argument("mode",choices=["write","replay"])
    arg.add_argument("path",type=Path)
    arg.add_argument("--no-symmetry",action="store_true")
    arg.add_argument("--free-old",default="",help="comma-separated prior primes to refit jointly")
    args=arg.parse_args()
    freed={int(p) for p in args.free_old.split(",") if p}
    d,pts=get_data(freed);top,dom,clauses,pc=encode(d,pts,not args.no_symmetry)
    if args.mode=="write":
        with args.path.open("w") as out:
            out.write(f"p cnf {top} {len(clauses)}\n")
            for row in clauses:out.write(" ".join(map(str,row))+" 0\n")
        print(json.dumps(dict(variables=top,clauses=len(clauses),distinct_point_clauses=pc,
                              fine_children=len(pts),symmetry=not args.no_symmetry)))
        return
    model_lines=args.path.read_text().splitlines()
    assert any(z.strip()=="s SATISFIABLE" for z in model_lines),"expected SATISFIABLE with model"
    positive={int(v) for z in model_lines if z.startswith("v ") for v in z[2:].split() if int(v)>0}
    repair=[];m=1;M=6
    allrows=list(d["old"])
    for mapp,(p,e,a,b,g) in zip(dom,d["fresh"]):
        selected=[c for c,v in mapp.items() if v in positive]
        assert len(selected)==1
        repair.append([p,e,a,b,selected[0],g])
    allrows+=repair
    for p,e,a,b,c,g in allrows:
        residue=-pow(pow(g,c,p),-1,p)%p
        m+=M*((residue-m)*pow(M,-1,p)%p);M*=p
    assert all(any((a*k+b*l-c)%e==0 and (m*pow(2,k,p)*pow(3,l,p)+1)%p==0
                   for p,e,a,b,c,g in repair) for k,l in pts)
    assert gcd(m,6)==1 and m>max(r[0] for r in allrows)
    print(json.dumps(dict(vertical_step=d["vertical_step"],period=d["base_period"]*d["lift"],
                          m=str(m),modulus=str(M),fine_children=len(pts),remaining_holes=0,
                          rows=repair),indent=2))
if __name__=="__main__": main()
