"""All affine rescalings that retain at least one point of the archived, 2-torsion-closed pool."""
import json
from fractions import Fraction as Q
from math import gcd,prod,isqrt
from sys import stdin
from sympy import divisors
from pair_bound import MODELS,model

def models_at(A,B,X):
    N,D=X.numerator,X.denominator
    if X<=B or D>=A*(X-B)/(B*(A+B)):
        return [],False
    # Enumerate e=(N+AD)-AD*d1, positive because O>B.
    # e divides N(N+AD), and e<N because d1>=2.
    common=A*D
    divis={int(l)*int(r) for l in divisors(N) for r in divisors(N+common)}
    out=[]
    for e in sorted(divis):
        if e<=0 or e>=N or (N+common-e)%common:continue
        d1=(N+common-e)//common
        O=(X+A)/d1-A
        if not B<O<X:continue
        ratios=[(X-r)/(O-r) for r in [-A,0,B]]
        if not all(d.denominator==1 and d>=2 for d in ratios):continue
        ds=list(map(int,ratios));z=prod(ds);y=isqrt(z)
        if y*y!=z:continue
        t=gcd(*(g-1 for g in ds));abc=[(g-1)//t for g in ds]
        assert all(abc[k]<abc[k+1] for k in [0,1])
        assert prod(1+a*t for a in abc)==y**2
        out.append(dict(abc=abc,t=t,y=y,O=str(O),X=str(X)))
    return out,True

def main():
    for line in stdin:
        r=json.loads(line);A,B,_,(C,z,s)=model(MODELS[r['curve']])
        result=[];count=0;outer=0
        for t in r['xs']:
            X=(C*Q(t)-z)/s**2
            if X>B:outer+=1
            rec,eligible=models_at(A,B,X);result+=rec;count+=eligible
        print(json.dumps(dict(curve=r['curve'],all=len(r['xs']),outer=outer,eligible=count,anchored=result),separators=(',',':')))
if __name__=='__main__':main()
