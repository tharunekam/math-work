"""Cross all four full Mordell–Weil bases on the t=2 numerical strip."""
from functools import reduce
from itertools import combinations,product
from pathlib import Path
import argparse
import re
from fractions import Fraction as F
import numpy as np
from sympy import primerange,integer_nthroot
from picard_corner_search import add,mul,red,roots,point

def group(coords,basis,p=0):
    v=None
    for i,P in zip(coords,basis):v=add(v,mul(i,P,p),p)
    return v

def locs(coeffs,basis,d,p):
    a=[tuple(red(v,p) for v in P) for P in basis]; s=red(d,p)
    vals={}; n=max(max(map(abs,ns)) for ns in coeffs)
    multiples=[{i:mul(i,Q,p) for i in range(-n,n+1)} for Q in a]
    out=[]
    for ns in coeffs:
        P=None
        for i,seq in zip(ns,multiples):P=add(P,seq[i],p)
        if P not in vals:
            vals[P]=-1 if P is None or P[0]==0 else pow((P[1]-36*s)*pow(6*P[0]%p,-1,p)%p,3,p)
        out.append(vals[P])
    return np.array(out,dtype=np.int64)

def gendata(raw,scale,d,old,cap):
    pts=[(F(x)*scale**2,F(y)*scale**3) for x,y in raw]
    assert all(y*y==x**3-432*d*d for x,y in pts)
    n=len(pts); nz={k for k in product(range(-4,5),repeat=n) if any(k)}
    skip={k for k in nz if group(k,pts) in old}
    assert len(skip)==2,(skip,old)
    cs=[s for s in product(range(-cap,cap+1),repeat=n) if any(s) and s not in skip]
    return pts,cs,skip

def run(ra,co):
    L=[37734,169233,293266];U=[188670,225777,317098]
    d=U[0]**3-L[0]**3
    lines=Path(__file__).with_name('picard_t2_rank.log').read_text().splitlines()
    def parse(line):return [tuple(map(F,r)) for r in re.findall(r'\[(-?[\d/]+), (-?[\d/]+)\]',line)]
    total=0
    for k,(i,j) in enumerate(combinations(range(3),2)):
        h0=37734;c=int(lines[k+1].split(' c ')[1].split()[0]);g=L[j]**3-L[i]**3
        row,rs,skipr=gendata(parse(lines[0]),h0,d,[point(F(L[a]),F(U[a])) for a in [i,j]],ra)
        col,cs,skipc=gendata(parse(lines[k+1]),c,g,[point(F(z[i]),F(z[j])) for z in [L,U]],co)
        nr,nc=len(rs),len(cs); survivors=[]
        # Cache all local axis evaluations, then stream the Cartesian product in batches.
        tables=[]
        for p in primerange(97,1600):
            if p%3!=1 or d%p==0 or g%p==0:continue
            try:R=locs(rs,row,F(d),p);C=locs(cs,col,F(g),p)
            except ValueError:continue
            test=np.zeros(p,dtype=bool);test[[pow(x,3,p) for x in range(p)]]=True
            tables.append((p,R,C,test,pow(L[i],3,p)))
            if len(tables)>=44:break
        for a in range(0,nr,64):
            v=np.arange(a*nc,min(a+64,nr)*nc,dtype=np.int64)
            for p,R,C,ok,old in tables:
                r,cx=R[v//nc],C[v%nc];v=v[(r<0)|(cx<0)|ok[(r+cx-old)%p]]
                if len(v)==0:break
            survivors.extend((rs[h//nc],cs[h%nc]) for h in v)
        hits=[]
        for rr,cc in survivors:
            l,u=roots(group(rr,row),d);b,v=roots(group(cc,col),g)
            if min(l,u,b,v)<=0:continue
            n=l**3+b**3-L[i]**3
            if n<=0:continue
            x,yes=integer_nthroot(n.numerator,3);y,also=integer_nthroot(n.denominator,3)
            if yes and also:
                z=F(x,y); vals=[L[i],U[i],b,L[j],U[j],v,l,u,z]
                if len(set(vals))==9:hits.append((rr,cc,vals))
        print("pair",i+1,j+1,"caps",ra,co,"ranks",len(row),len(col),"old row coefficients",sorted(skipr),"old column coefficients",sorted(skipc),"tested",nr*nc,"local survivors",len(survivors),"positive hits",hits,flush=True)
        total+=nr*nc
    print("all comparisons",total)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('rowcap',type=int);ap.add_argument('colcap',type=int);args=ap.parse_args();run(args.rowcap,args.colcap)
