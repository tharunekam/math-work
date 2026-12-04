"""Rebase an AP of square values at its primitive integral input and test all divisor inputs."""
from math import prod,gcd,isqrt
from sympy import divisors
from pathlib import Path
import json
D=Path(__file__).resolve().parent
def model(values):
    a,b,c=sorted(values)
    if a<=1 or 2*b!=a+c:return None
    h=gcd(a-1,b-a)
    if h<2:return None
    abc=tuple((v-1)//h for v in [a,b,c]);xs=[]
    for x in divisors(h):
        f=prod(z*x+1 for z in abc)
        if isqrt(f)**2==f:xs.append(x)
    assert xs[-1]==h and gcd(*abc)==1
    return abc,xs
def run(M,T):
    found={};candidates=0
    for t in range(1,T+1):
        for m in range(2,M+1):
            for n in range(1,m):
                if (m+n)%2==0 or gcd(m,n)>1:continue
                roots=[abs(m*m-2*m*n-n*n),m*m+n*n,abs(m*m+2*m*n-n*n)]
                z=model([(t*u)**2 for u in roots])
                if z is None:continue
                candidates+=1;abc,xs=z
                if len(xs)>1:
                    found.setdefault(abc,set()).update(xs)
    return dict(M=M,T=T,primitive_candidates=candidates,found=[dict(abc=a,x=sorted(xs)) for a,xs in sorted(found.items(),key=lambda p:(-len(p[1]),p[0]))])
if __name__=='__main__':
    d=run(60,10);(D/'divisor-lift.json').write_text(json.dumps(d,indent=2)+'\n');print(d['primitive_candidates'],len(d['found']),d['found'][:12])
