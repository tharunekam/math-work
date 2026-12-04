"""Find square-discriminant line matches in independently generated smooth rectangles."""
from itertools import combinations
from fractions import Fraction as F
from math import isqrt,gcd,lcm
from collections import defaultdict,Counter
from pathlib import Path
import json
from sympy import primerange

def lines(U,V):
    pts=[(u,v) for u in U for v in V];d=defaultdict(set)
    for (u,v),(U1,V1) in combinations(pts,2):
        dx=u-v-U1+V1
        if dx==0:continue
        n=(u-U1)*(v-V1)*(V1+u)*(U1+v)
        if n<=0:continue
        s=isqrt(n)
        if s*s!=n:continue
        beta=F(u*v-U1*V1,dx);t=F(s,abs(dx))
        key=(beta,t);d[key].update(((u,v),(U1,V1)))
    return d

def result(U,V,y):
    rows=lines(U,V);best=max(rows.values(),key=len,default=set());m=len(best)
    if not best:return dict(maximum=0)
    key=next(k for k,x in rows.items() if x==best);b,t=key
    exact={(u,v) for u in U for v in V if (u+b)*(v-b)==-t*t}
    assert exact==best and len({i for i,j in best})==len({j for i,j in best})==m
    W=[(u+b+t)/(u+b-t) for u,v in sorted(best)]
    dz=lcm(*(q.denominator for q in W));ns=[int(q*dz) for q in W]
    h=gcd(*ns);A=sorted(abs(a//h) for a in ns);assert len(A)==len(set(A)) and min(A)>0
    primes=list(primerange(1,y+1))
    def good(n):
        for p in primes:
            while n%p==0:n//=p
        return n==1
    for n in A:assert good(n)
    for a,b1 in combinations(A,2):assert good(a+b1)
    return dict(maximum=m,eligible_lines=len(rows),maximizers=sum(len(s)==m for s in rows.values()),witness_pairs=sorted(best),beta=str(b),t=str(t),primitive_A=A)

def run(H=12000):
    Vs=((0,1,2,3,4,5),(0,1,3,6,10,15),(0,1,4,9,16,25),(0,1,2,4,8,16),(0,3,5,8,12,20),(0,2,7,17,29,43))
    out=[]
    for y in (13,19,29,37):
        S=bytearray([1])*(H+44);S[0]=0
        for p in primerange(y+1,len(S)):S[p::p]=bytes(len(S[p::p]))
        for V in Vs:
            U=[a for a in range(1,H+1) if all(S[a+v] for v in V)]
            row=result(U,V,y);row.update(y=y,V=V,U=U,largest_translate=max(Counter(u-v for u in U for v in V).values()))
            out.append(row)
    return out
if __name__=='__main__':
    out=run();o=dict(upper_bound=12000,scope='All admissible lines determined by at least two grid points in the 24 independently specified rectangles; no global clique maximum.',rows=out)
    Path(__file__).with_name('direct-incidence.json').write_text(json.dumps(o,separators=(',',':'))+'\n')
    print([(y,max(r['maximum'] for r in out if r['y']==y)) for y in (13,19,29,37)])
