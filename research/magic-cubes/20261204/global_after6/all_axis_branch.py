"""Exhibit three simple zeros preventing a rational parametrization of a third root."""
from pathlib import Path
from math import gcd,isqrt
import sys
from sympy import primerange
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'highrank_after6'))
from cubic_radical_sieve import add,neg,div,value
from functools import lru_cache
from itertools import combinations

FAMILIES=[(-8,1,2),(9,1,-3)]
CAPS=[[26,27,559],[24,24,216]]
PAIRS=[(0,1,2),(0,2,1),(1,2,0)]

def mult(g,n,M):
    if n<0:return neg(mult(g,-n,M),M)
    z=None
    while n:
        if n%2:z=add(z,g,M)
        n//=2
        if n:g=add(g,g,M)
    return z

def W(u,l,d,M):
    x=div(12*d,u-l,M)
    return x,3*x*(u+l)%M

def pair(u,M,f,idx):
    d=(pow(u,3,M)-1)%M
    if gcd(d,M)!=1:raise ValueError
    g=W(u,1,d,M)
    vs=[]
    for k in FAMILIES[f]:
        pt=mult(g,k,M)
        if pt is None:raise ValueError
        x,y=pt
        vs.append((div(y+36*d,6*x,M),div(y-36*d,6*x,M)))
    i,j,k=PAIRS[idx]
    ui,li=vs[i];uj,lj=vs[j];uk,lk=vs[k]
    di=(pow(lj,3,M)-pow(li,3,M))%M
    if gcd(di,M)!=1:raise ValueError
    return di,(pow(lk,3,M)-pow(li,3,M))%M,W(lj,li,di,M),W(uj,ui,di,M)

def at(u,mod,m,n,f,idx):
    d,e,P,Q=pair(u,mod,f,idx)
    return value(d,e,add(mult(P,m,mod),mult(Q,n,mod),mod),mod)

def run(f,idx):
    cap=CAPS[f][idx];b=isqrt(cap)
    keys={(m,n) for m in range(-b,b+1) for n in range(-b,b+1) if 1<m*m+n*n<=cap}
    unresolved=set(keys);done={}
    for pp in primerange(11,3500):
        if not unresolved:break
        p=int(pp);roots={m:[] for m in unresolved}
        for u in range(p):
            try:
                d,e,P,Q=pair(u,p,f,idx)
                x=[mult(P,i,p) for i in range(-b,b+1)]
                y=[mult(Q,i,p) for i in range(-b,b+1)]
            except ValueError:continue
            solved=[]
            for m,n in unresolved:
                try:
                    if value(d,e,add(x[m+b],y[n+b],p),p):continue
                    f0=at(u,p*p,m,n,f,idx);f1=at(u+p,p*p,m,n,f,idx)
                    if f0%p or (f1-f0)%p:continue
                    dp=(f1-f0)//p%p
                    if not dp:continue
                    roots[m,n].append((u,dp))
                    if len(roots[m,n])==3:solved.append((m,n))
                except ValueError:continue
            for mn in solved:
                done[mn]=[p,*sum((list(t) for t in roots[mn]),[])]
                unresolved.remove(mn)
            if not unresolved:break
        if pp<70 or len(unresolved)<9 or pp%100<4:
            print(f,idx,'p',p,'certified',len(done),'remaining',len(unresolved),flush=True)
        if p%30 in (1,7) or not unresolved:
            with (here/f'branch_{f}_{idx}.tsv').open('w') as out:
                for mn,v in sorted(done.items()):print(*mn,*v,file=out)
    print('total',f,idx,'cases',len(keys),'remaining',sorted(unresolved),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
