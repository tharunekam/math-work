"""Independently evaluate every finite-exception case using group addition on the monic cubic."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent

def pell_pairs(bound):
    # Exhaust the four reduced seeds directly, and invert the norm-one unit above 22.
    seen=set()
    for z in range(1,23):
        u=isqrt(33*z*z-32)
        if u*u!=33*z*z-32:continue
        while u<=33*bound+23:
            if u>23 and u%33==23:seen.add(((u-23)//33,z))
            u,z=23*u+132*z,4*u+23*z
    return sorted(seen)

@lru_cache(maxsize=64)
def curve(t):
    b=12*t+7;c=12*t*t+19*t+8;L=b*c;A=L+c+b;B=L*(1+b+c)
    P=(Q(0),Q(L));q=4*t+1;V=(Q(L*q),Q(4*L*(2*t+1)*(3*t+1)*(4*t+3)))
    def add(P,Qp):
        if P is None:return Qp
        if Qp is None:return P
        x,y=P;z,w=Qp
        if x==z:
            if y==-w:return None
            assert y==w;s=(3*x*x+2*A*x+B)/(2*y)
        else:s=(y-w)/(x-z)
        h=s*s-A-x-z
        return h,s*(x-h)-y
    def mul(P,k):
        if k<0:return mul((P[0],-P[1]),-k)
        R=None
        while k:
            if k&1:R=add(R,P)
            k//=2
            if k:P=add(P,P)
        return R
    # shell.py uses u=L(x+1); its original extreme root order is -1,-1/b,-1/c.
    torsion=[None,(Q(-L),Q(0)),(Q(-c),Q(0)),(Q(-b),Q(0))]
    return L,add,mul,P,V,torsion

def check(r):
    m,n=r['m'],r['n']; charts=r['charts']
    allp=pell_pairs(max(c['bound'] or 0 for c in charts))
    cnt=0
    for t,s in allp:
        L,add,mul,P,Qp,ts=curve(t);V=add(mul(P,m),mul(Qp,n))
        for c in charts:
            if c['bound'] is None or c['bound']<t:continue
            p=add(V,ts[c['j']]);cnt+=1
            if p is None:assert t in c['poles'];continue
            x=p[0]/L
            hits={z[0]:z[2] for z in c['integral']}
            assert (x.denominator==1)==(t in hits)
            if x.denominator==1:assert hits[t]==int(x)
    assert cnt==sum(c['specializations'] for c in charts)
    return cnt

if __name__=='__main__':
    p=Path(sys.argv[1]);rs=list(map(json.loads,p.read_text().splitlines()))
    with ProcessPoolExecutor(max_workers=3) as pool:count=sum(pool.map(check,rs,chunksize=1))
    receipt={'source':p.name,'vectors':len(rs),'independent_group_addition_checks':count,'result':'all integral values and poles agree'}
    p.with_suffix('.replay.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt)
