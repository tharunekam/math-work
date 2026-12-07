#!/usr/bin/env python3
"""Rebuild the compatible two-dimensional phase fit and its unconditional density bound."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from math import gcd,lcm
import json
import subprocess
import sys
from four_fifths import D,E,extend,prime
from phase48 import prime_factors,sieve

if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
plane=(0,0,1,0,1)

def intersect(L,r):
    if L is None: return None
    x,y,A,C,B=L
    a,b,z,n=r
    alpha,beta,gamma=a*A+b*C,b*B,z-a*x-b*y
    d=gcd(beta,n);t=gcd(alpha,d)
    if gamma%t: return None
    step,width=d//t,n//d
    u=(gamma//t)*pow(alpha//t,-1,step)%step if step!=1 else 0
    v=((gamma-alpha*u)//d)*pow(beta//d,-1,width)%width if width!=1 else 0
    slope=(-alpha*step//d)*pow(beta//d,-1,width)%width if width!=1 else 0
    return x+A*u,(y+C*u+B*v)%(B*width),A*step,(C*step+B*slope)%(B*width),B*width

def meet(L,event):
    for r in event:
        L=intersect(L,r)
        if L is None: break
    return L

def gain_bound(old,new,support):
    Q=lcm(E,*(r[1] for r in old))
    area=Q*Q
    def event(row): return [(row[2],row[3],row[4],row[1])]
    prefix=[[(1,0,0,7),(0,1,0,7)]]+[event(r) for r in old[:support]]
    tail=[event(r) for r in old[support:]]
    def escape(L,start=0):
        if L is None: return 0
        value=area//(L[2]*L[4])
        for i in range(start,len(prefix)):
            part=meet(L,prefix[i])
            if part is not None: value-=escape(part,i+1)
        return value
    used=[]
    gain=0
    for row in new:
        C=meet(plane,event(row))
        value=escape(C)-sum(escape(meet(C,t)) for t in tail)
        if value<=0: continue
        overlap=sum(escape(meet(C,prev)) for prev in used)
        if value>overlap:
            used.append(event(row));gain+=value-overlap
    return F(gain,area),len(used)

def validate_event(row,m):
    p,e,a,b,c,g=row[:6]
    assert prime(p) and 0<g<p and (p-1)%e==0 and gcd(gcd(a,b),e)==1
    assert pow(g,e,p)==1 and all(pow(g,e//q,p)!=1 for q in prime_factors(e))
    assert pow(g,a,p)==2 and pow(g,b,p)==3 and pow(g,c,p)*m%p==p-1

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--support",type=int,default=10)
    parser.add_argument("--replay-baseline",action="store_true")
    args=parser.parse_args()
    cert=json.loads((here/"compatible-fit.json").read_text())
    joint=json.loads((here.parent/"combined-plus-four.json").read_text())
    fifth=json.loads((here.parent/"fifth-diagonal.json").read_text())
    M,X,m=(int(joint[k]) for k in ("modulus","root","residue"))
    assert M%int(fifth["modulus"])==0 and X%int(fifth["modulus"])==int(fifth["root"])
    assert pow(X,7,M)==m
    initial=M
    extra=[(1481,308),(1777,1282)]+[(r["p"],r["x"])
             for r in json.loads((here/"pencil17.json").read_text())]
    for p,x in extra: X,M=extend(X,M,x,p)
    old,new=cert["old"],cert["new"]
    expected={p for p in sieve(cert["supersetLimit"]) if initial%p==0}|{r[0] for r in extra}
    assert {r[0] for r in old}==expected and len(old)==len(expected)==287
    for r in old: validate_event(r,pow(X,7,r[0]))
    # Recompute the earlier four-fifths input directly. This is quick without Node replay.
    command=[sys.executable,str(here/"four_fifths.py")]
    if args.replay_baseline: command.append("--replay-baseline")
    report=json.loads(subprocess.run(command,capture_output=True,text=True,check=True).stdout)
    U=F(report["worst_local_escape"])
    for p,q,h,x in json.loads((here/"four-fifths.json").read_text()):
        X,M=extend(X,M,x,p)
    T=cert["period"]
    assert E%T==0 and len(new)==226 and len({r[0] for r in new})==226
    for r in new:
        p,e,a,b,c,g,x=r
        assert p<=cert["searchLimit"] and T%e==0 and M%p
        validate_event(r,pow(x,7,p))
        X,M=extend(X,M,x,p)
    assert X**7>max(r[0] for r in old+new) and gcd(X,6)==1
    gain,used=gain_bound(old,new,args.support)
    improved=D+gain
    final=1-(1-improved)*U
    if args.support==10: assert final>F(8054,10000)
    print(json.dumps({"support":args.support,"replayed_98":args.replay_baseline,
                      "root_digits":len(str(X)),"modulus_digits":len(str(M)),
                      "selected_new_primes":used,"bounded_extra_gain":str(gain),
                      "improved_base":str(improved),"global_lower_bound":str(final),
                      "lower_decimal":float(final)},sort_keys=True))
if __name__=="__main__": main()
