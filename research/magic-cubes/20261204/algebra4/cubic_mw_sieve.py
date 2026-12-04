"""Trace-zero p-adic rank checks and independent two-dimensional MW sieve."""
from fractions import Fraction as F
from math import lcm
from itertools import combinations
from pathlib import Path
import sys
import numpy as np
from sympy import primerange

aa=721;BB=142274;dd=F(BB,aa)-2
A=-27-6*dd;B=54+18*dd+dd*dd
Cpts=[(F(6,11),2*2**3+aa-F(6,11)**3),(F(120,17),2*15**3+aa-F(120,17)**3)]

def vr(v,q):
    return v.numerator*pow(v.denominator,-1,q)%q
def known(c,q):
    res=[];d=vr(dd,q)
    for x,y in Cpts:
        z=vr(x,q)*pow(c,-1,q)%q
        u=(z+pow(z,-1,q))%q
        v=vr(y/aa,q)*(z+1)*pow(z,-2,q)%q
        inv=pow(u+2,-1,q)
        P=(d*inv+3)%q,d*v*inv*inv%q
        assert (P[1]**2-P[0]**3-vr(A,q)*P[0]-vr(B,q))%q==0
        res.append(P)
    return res
def add(P,Q,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u:
        if (y+v)%p==0:return None
        m=(3*x*x+vr(A,p))*pow(2*y,-1,p)%p
    else:m=(v-y)*pow(u-x,-1,p)%p
    r=(m*m-x-u)%p
    return r,(m*(x-r)-y)%p
def allmul(G,p):
    out=[None];P=G
    while P is not None:
        out.append(P);P=add(P,G,p)
    return out
def ufun(P,p):
    if P is None:return -2%p
    x=(P[0]-3)%p
    if not x:return p
    u=(vr(dd,p)*pow(x,-1,p)-2)%p
    return (u**3-3*u)%p
def local(p):
    cs=[x for x in range(p) if (x**3-aa)%p==0]
    if len(cs)!=3:return
    try:g=[known(x,p) for x in cs]
    except ValueError:return
    T=(3,vr(dd,p));tor=allmul(T,p)
    if len(tor)!=3:return
    tables=[[allmul(G,p) for G in vals] for vals in g]
    per=lcm(*(len(t) for ts in tables for t in ts))
    N=p+1+sum(0 if (h:=(x**3+vr(A,p)*x+vr(B,p))%p)==0 else (1 if pow(h,(p-1)//2,p)==1 else -1) for x in range(p))
    # Compute [N]P's formal uniformizer -x/y up to p².
    logs=[]
    q=p*p
    try:
        for j,c0 in enumerate(cs):
            c=(c0+(aa-c0**3)*pow(3*c0*c0,-1,q))%q
            assert (c**3-aa)%q==0
            lifted=known(c,q);row=[]
            for h,G in enumerate(lifted):
                n=len(tables[j][h])
                if n<3 or not G[1]%p:raise ValueError
                U=G
                for k in range(2,n):U=add(U,G,q)
                assert (U[1]+G[1])%p==0
                formal=(U[0]-G[0])*pow(U[1]-G[1],-1,q)%q
                assert formal%p==0 and N%n==0
                row.append((formal//p*(N//n))%p)
            logs.append(row)
        assert all(sum(r[i] for r in logs)%p==0 for i in (0,1))
        rank=2 if any((x[0]*y[1]-x[1]*y[0])%p for x,y in combinations(logs,2)) else 1
    except ValueError:rank=None
    allowed=np.empty((3,per,per),dtype=bool)
    for it,S in enumerate(tor):
        images=[]
        for ts in tables:
            base=np.array([[ufun(add(add(P,Q,p),S,p),p) for Q in ts[1]] for P in ts[0]],dtype=np.int32)
            images.append(np.tile(base,(per//len(ts[0]),per//len(ts[1]))))
        allowed[it]=(images[0]==images[1])&(images[1]==images[2])
    return per,allowed,logs,rank
def search(radius):
    rows=[]
    for p in primerange(11,500):
        if (6*7*19*31*61*103*163)%p==0:continue
        p=int(p);data=local(p)
        if data:
            per,allow,logs,rank=data
            print("p",p,"period",per,"per-torsion residue counts",[int(a.sum()) for a in allow],"formal logs",logs,"rank",rank,flush=True)
            rows.append((p,per,allow))
    rows.sort(key=lambda x:x[2].sum()/x[1]**2)
    answers=[]
    for tor in range(3):
        _,first,mask=rows[0]
        for a,b in zip(*np.nonzero(mask[tor])):
            m=np.arange(-radius+(a+radius)%first,radius+1,first,dtype=np.int64)
            n=np.arange(-radius+(b+radius)%first,radius+1,first,dtype=np.int64)
            m,n=np.broadcast_arrays(m[:,None],n[None,:]);m=m.flatten();n=n.flatten()
            for _,per,allow in rows[1:]:
                good=allow[tor,m%per,n%per];m=m[good];n=n[good]
                if not len(m):break
            answers.extend((tor,int(x),int(y)) for x,y in zip(m,n))
    print("radius",radius,"surviving triples",len(answers),sorted(answers),flush=True)
    Path(__file__).with_name('cubic_mw_survivors.tsv').write_text('tors A B\n'+'\n'.join(' '.join(map(str,t)) for t in sorted(answers))+'\n')

if __name__=='__main__':search(int(sys.argv[1]))
