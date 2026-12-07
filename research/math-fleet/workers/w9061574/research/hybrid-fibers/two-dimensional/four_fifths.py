#!/usr/bin/env python3
"""Verify a four-fifths plane-coverage extension of the simultaneous CRT progression."""
import argparse
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import subprocess
import sys

if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
B=120
E=29187512660163177847374273530007502006400160168000
D=Fraction(106681918879463865329282409875519079240577350469666813,
           140975686148588149002817741149936234690912773611440000)
locked=[5,7,11,13,31,41,61,241]

def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))

def order(a,p):
    n=p-1
    rest=n
    d=2
    factors=[]
    while d*d<=rest:
        if rest%d==0:
            factors.append(d)
            while rest%d==0:
                rest//=d
        d+=1
    if rest>1:
        factors.append(rest)
    for d in factors:
        while n%d==0 and pow(a,n//d,p)==1:
            n//=d
    return n

def extend(x,n,a,p):
    assert gcd(n,p)==1 and 0<=x<n and 0<=a<p
    y=x+n*((a-x)*pow(n,-1,p)%p)
    assert y%n==x and y%p==a and y<n*p
    return y,n*p

def main():
    args=argparse.ArgumentParser()
    args.add_argument("--replay-baseline",action="store_true",
                      help="also rerun the earlier exact 98-prime Node checker")
    args=args.parse_args()
    fifth=json.loads((here.parent/"fifth-diagonal.json").read_text())
    joint=json.loads((here.parent/"combined-plus-four.json").read_text())
    M,X,m=(int(joint[k]) for k in ("modulus","root","residue"))
    S=int(fifth["modulus"])
    assert M%S==0 and X%S==int(fifth["root"])
    assert pow(X,7,M)==m and E%B==0 and E%7==0
    if args.replay_baseline:
        checker=here.parent.parent/"periodic-diagonal"/"crt-transfer.mjs"
        result=subprocess.run(["node",str(checker),str(here.parent/"fifth-diagonal.json"),
                               "1000000"],capture_output=True,text=True,check=True)
        record=json.loads(result.stdout)["withSeventhPower"]
        assert int(record["period"])==E
        value=record["covered"]
        assert Fraction(int(value["numerator"]),int(value["denominator"]))==D
    xs=[(1481,308),(1777,1282)]
    xs.extend((r["p"],r["x"]) for r in json.loads((here/"pencil17.json").read_text()))
    for p,x in xs: X,M=extend(X,M,x,p)
    for p in locked:
        assert prime(p) and M%p==0 and pow(2,B,p)==pow(3,B,p)==1
        assert pow(X,7,p)==m%p
    cells=[(k,l) for k in range(B) for l in range(B)
           if all((m*pow(2,k,p)*pow(3,l,p)+1)%p for p in locked)]
    assert len(cells)==6677
    rows=json.loads((here/"four-fifths.json").read_text())
    assert len(rows)==184 and len({p for p,q,h,x in rows})==184
    assert len({q for p,q,h,x in rows})==184
    escaped=[1]*len(cells)
    denominator=1
    for p,q,h,x in rows:
        assert prime(p) and prime(q) and E%q and B%h==0 and gcd(q,h)==1
        assert gcd(M,p)==1 and 0<x<p and lcm(order(2,p),order(3,p))==h*q
        residue=pow(x,7,p)
        assert pow(-residue,h*q,p)==1
        a,b,s=pow(2,q,p),pow(3,q,p),pow(-residue,q,p)
        K=[pow(a,k,p) for k in range(B)]
        L=[pow(b,l,p) for l in range(B)]
        for i,(k,l) in enumerate(cells):
            eligible=(s*K[k]*L[l])%p==1
            escaped[i]*=q-1 if eligible else q
        denominator*=q
        X,M=extend(X,M,x,p)
    assert X**7>max(p for p,q,h,x in rows) and gcd(X,6)==1
    largest=max(escaped)
    worst=Fraction(largest,denominator)
    lower=1-(1-D)*worst
    assert lower>Fraction(4,5)
    print(json.dumps({"baseline_replayed":args.replay_baseline,"base_period":E,
                      "projection_period":B,"residual_classes":len(cells),
                      "new_primes":len(rows),"root_digits":len(str(X)),
                      "modulus_digits":len(str(M)),"period_digits":len(str(E*denominator)),
                      "worst_local_escape":str(worst),"global_lower_bound":str(lower),
                      "decimal_lower_bound":float(lower),
                      "worst_classes":[cell for cell,n in zip(cells,escaped)
                                       if n==largest]},sort_keys=True))
if __name__=="__main__":
    main()
