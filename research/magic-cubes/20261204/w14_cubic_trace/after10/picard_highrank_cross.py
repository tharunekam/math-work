"""Simultaneously vary both elliptic directions on a high-rank Picard core."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import prod
import argparse,json,re
import numpy as np
from sympy import integer_nthroot,primerange
from picard_corner_search import add,mul,red,point,roots
from picard_t2_cross import group

def parse_pts(line):
    return [tuple(map(F,r)) for r in re.findall(r'\[(-?[\d/]+), (-?[\d/]+)\]',line)]

def axis_mod(pts,d,n,p):
    digits=range(-n,n+1);length=2*n+1
    def code(P):return 0 if P is None else 1+P[0]+p*P[1]
    def dec(k):return None if k==0 else ((int(k)-1)%p,(int(k)-1)//p)
    arr=np.zeros(1,dtype=np.int64)
    for P in pts:
        Q=tuple(red(v,p) for v in P);sh=[mul(i,Q,p) for i in digits]
        vals,ind=np.unique(arr,return_inverse=True);amap=np.array([[code(add(dec(k),T,p)) for T in sh] for k in vals],dtype=np.int64)
        arr=amap[ind,:].reshape(-1)
    vals,ind=np.unique(arr,return_inverse=True)
    def lower(k):
        P=dec(k)
        return -1 if P is None or P[0]==0 else pow((P[1]-36*d)*pow(6*P[0]%p,-1,p)%p,3,p)
    return np.array([lower(k) for k in vals],dtype=np.int64)[ind],arr

def idx2digits(idx,n,r):
    ds=[]
    for _ in range(r):idx,dig=divmod(idx,2*n+1);ds.append(dig-n)
    return tuple(reversed(ds))

def run(which,n,m):
    case=json.loads(Path('picard_selected_cores.json').read_text())[str(which)];data=case['core'];t,vs,s,g,op=(data[k] for k in ('t','z','m','g','cb'))
    s=F(s,g);d=vs[1]**3-vs[0]**3;h=vs[2]**3-vs[0]**3
    source=case['source']
    targ=case['opposite']
    rs=[(x*s*s,y*s**3) for x,y in parse_pts(source)];cs=[(x*op**2,y*op**3) for x,y in parse_pts(targ)]
    assert all(y*y==x**3-432*d*d for x,y in rs) and all(y*y==x*x*x-432*h*h for x,y in cs)
    nr,nc=(2*n+1)**len(rs),(2*m+1)**len(cs)
    rcontrol=[point(F(vs[0]),F(vs[1])),point(F(vs[2]),F(vs[3]))]
    ccontrol=[point(F(vs[0]),F(vs[2])),point(F(vs[1]),F(vs[3]))]
    bad1=[np.ones(nr,dtype=bool) for _ in range(2)];bad2=[np.ones(nc,dtype=bool) for _ in range(2)]
    tables=[]
    for p in primerange(97,3000):
        if p%3!=1 or d%p==0 or h%p==0:continue
        try:
            r,c=axis_mod(rs,d%p,n,p),axis_mod(cs,h%p,m,p)
            def code(P):return 1+red(P[0],p)+p*red(P[1],p)
            r0=list(map(code,rcontrol));c0=list(map(code,ccontrol))
        except ValueError:continue
        for i in range(2):bad1[i]&=(r[1]==r0[i]);bad2[i]&=(c[1]==c0[i])
        cube=np.zeros(p,dtype=bool);cube[[pow(z,3,p) for z in range(p)]]=True
        tables.append((p,r[0],c[0],cube,pow(vs[0],3,p)))
        if len(tables)==43:break
    def controls(bad,gs,n,ctrl):
        final=set()
        for i,z in enumerate(bad):
            for x in np.flatnonzero(z):
                if group(idx2digits(x,n,len(gs)),gs)==ctrl[i]:final.add(int(x))
        return final
    rb=controls(bad1,rs,n,rcontrol);cb=controls(bad2,cs,m,ccontrol)
    ri=np.array([i for i in range(nr) if i!=nr//2 and i not in rb],dtype=np.int64)
    ci=np.array([i for i in range(nc) if i!=nc//2 and i not in cb],dtype=np.int64)
    print("core",which,"t",t,"old roots",vs,"dimensions",len(rs),len(cs),"caps",n,m,"old omitted",rb,cb,"tests",len(ri)*len(ci),flush=True)
    tables=[(p,r[ri],c[ci],ok,l) for p,r,c,ok,l in tables]
    runs=[];nw=len(ci);sz=max(1,450000//nw)
    for first in range(0,len(ri),sz):
        v=np.arange(first*nw,min(first+sz,len(ri))*nw,dtype=np.int64)
        for p,r,c,ok,old in tables:
            a,b=r[v//nw],c[v%nw];v=v[(a<0)|(b<0)|ok[(a+b-old)%p]]
            if not len(v):break
        runs.extend((ri[x//nw],ci[x%nw]) for x in v)
    print("local survivors",len(runs),flush=True)
    for ii,jj in runs:
        a,b=idx2digits(ii,n,len(rs)),idx2digits(jj,m,len(cs));X,Y=group(a,rs),group(b,cs)
        u,v=roots(X,d),roots(Y,h)
        if u is None or v is None or min(u+v)<=0:continue
        q=u[0]**3+v[0]**3-vs[0]**3
        if q<=0:continue
        y,yes=integer_nthroot(q.numerator,3);z,ok=integer_nthroot(q.denominator,3)
        if yes and ok:
            grid=[vs[0],vs[1],v[0],vs[2],vs[3],v[1],u[0],u[1],F(y,z)]
            if len(set(grid))==9:print("CANDIDATE",a,b,grid,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('core',type=int);ap.add_argument('rowcap',type=int);ap.add_argument('colcap',type=int);a=ap.parse_args();run(a.core,a.rowcap,a.colcap)
