#!/usr/bin/env python3
"""Emit kernel-checkable equivalences for the committed integral quartic table."""
import argparse
import json
from functools import reduce
from math import gcd
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--j",type=int,action="append",default=[])
args=parser.parse_args()
base=Path(__file__).resolve().parent
models={(r["j"],r["id"]):r["F"] for r in json.loads((base/"forms.json").read_text())}
routes=json.loads((base/"unit-routes.json").read_text())
all_routes=[r for r in routes if not args.j or r["j"] in args.j]
def integer(x):
    return f"({x})" if x<0 else str(x)
def poly(f):
    return "⟨"+",".join(str(n) for n in f)+"⟩"
def primes(n):
    result=[]
    for p in range(2,n+1):
        if n%p==0:
            result.append(p)
            n //= p
            assert n%p
    assert n==1
    return result
def bezout(a,b):
    r,s,u,v=a,b,1,0
    while s:
        q=r//s
        r,s,u,v=s,r-q*s,v,u-q*v
    return r,u,(r-u*a)//b
print((base/"UnitTransport.lean").read_text())
print("namespace W9061577.UnitTable\nopen W9061577.UnitTransport")
print("set_option maxHeartbeats 5000000\nset_option maxRecDepth 12000")
ps=sorted({p for r in all_routes for p in primes(int(r["det"]))})
for p in ps: print(f"local instance : Fact (Nat.Prime {p}) := ⟨by norm_num⟩")
for row in all_routes:
    j,i,h=int(row["j"]),int(row["id"]),int(row["h"])
    a,b,c,d=map(int,row["M"])
    raw=list(map(int,models[j,i]))
    dest=list(map(int,row["F"]))
    content=reduce(gcd,raw,0)
    sign=1 if a*d-b*c>0 else -1
    den=abs(a*d-b*c)
    assert content>0 and h%content==0 and den*den==h
    prime_list=primes(den)
    tag=("m"+str(-j)) if j<0 else ("p"+str(j))
    print(f"\nnamespace {tag}_c{i}_h{h}")
    print(f"def source : Quartic := {poly(raw)}")
    print(f"def primitive : Quartic := {poly([n//content for n in raw])}")
    print(f"def target : Quartic := {poly(dest)}")
    print(f"theorem equivalent : Represents source {h} ↔ Represents target 1 := by")
    print("  apply transport source target",h,*(integer(x) for x in (a,b,c,d)),"(by norm_num)")
    print("  · intro u v\n    unfold Quartic.eval source target\n    ring")
    print("  · intro s t hz")
    if den==1:
        print(f"    refine ⟨{sign*d}*s+({-sign*b})*t,{-sign*c}*s+({sign*a})*t,?_,?_⟩ <;> ring")
    else:
        print(f"    have hprimitive : primitive.eval s t = {h//content} := by")
        print(f"      have hs : source.eval s t = {content}*primitive.eval s t := by unfold Quartic.eval source primitive; ring")
        print("      rw [hs] at hz\n      omega")
        entries=["u","v"]
        for p in prime_list:
            assert (h//content)%p==0
            print(f"    have h{p} := quotient_mod {p} primitive s t {h//content//p} (hprimitive.trans (by norm_num))")
            for letter,(x,y) in zip(entries,[(sign*d,-sign*b),(-sign*c,sign*a)]):
                print(f"    obtain ⟨{letter}{p},h{letter}{p}⟩ := adjugate_dvd {p} primitive {integer(x)} {integer(y)} (by decide) (by decide) s t h{p}")
        factors=[den//p for p in prime_list];cs=[1];r=factors[0]
        for value in factors[1:]:
            r,u,v=bezout(r,value)
            cs=[u*c for c in cs]+[v]
        assert sum(i*j for i,j in zip(cs,factors))==1
        expr=lambda l:"+".join(f"({z})*{l}{p}" for z,p in zip(cs,prime_list))
        for letter,(x,y) in zip(entries,[(sign*d,-sign*b),(-sign*c,sign*a)]):
            print(f"    have h{letter} : {den}*({expr(letter)})={x}*s+({y})*t := by")
            lin=" + ".join(f"({-z*(den//p)})*h{letter}{p}" for z,p in zip(cs,prime_list))
            print("      linear_combination "+lin)
        print(f"    refine ⟨{expr('u')},{expr('v')},?_,?_⟩ <;> linarith only [hu,hv]")
    print(f"end {tag}_c{i}_h{h}")
print("\nend W9061577.UnitTable")
