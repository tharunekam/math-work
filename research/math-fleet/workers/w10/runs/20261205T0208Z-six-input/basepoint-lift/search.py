"""Exact primitive-basepoint pullback on split minimal Weierstrass models."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd,lcm,isqrt,prod
import argparse,json
def root(v):
    if v<0:return None
    v=Q(v);p=isqrt(v.numerator);q=isqrt(v.denominator)
    return Q(p,q) if p*p==v.numerator and q*q==v.denominator else None
def view(a,x,y):
    a1,a2,a3,a4,a6=a
    assert y*y+a1*x*y+a3*y==x**3+a2*x*x+a4*x+a6
    return (2*y+a1*x+a3)/2

def cubic(a):
    a1,a2,a3,a4,a6=a
    return [(Q(a3*a3,4)+a6),(Q(a1*a3,2)+a4),(Q(a1*a1,4)+a2),Q(1)]
def evaluate(f,x):
    return ((x+f[2])*x+f[1])*x+f[0]

def minimal(a,xs):
    F=cubic(a);TT=set()
    for x in xs:
        v=evaluate(F,x);s=root(v)
        assert s is not None
        if not s:TT.add(x)
    if len(TT)>=2:
        t=-F[2]-sum(sorted(TT)[:2]);TT.add(t);assert len(TT)==3 and evaluate(F,t)==0
    return sorted(TT) if len(TT)==3 else []

def close_tors(rs,xs):
    new=set(xs)
    for x in xs:
        if x in rs:continue
        for i,t in enumerate(rs):
            j,k=[h for h in range(3) if h!=i]
            z=t+(t-rs[j])*(t-rs[k])/(x-t)
            assert root(prod(z-r for r in rs)) is not None
            new.add(z)
    return new

def fiber(rs,O,xs):
    ds=[O-r for r in rs];assert min(ds)>0
    L=Q(lcm(*(v.numerator for v in ds)),gcd(*(v.denominator for v in ds)))
    A=tuple(sorted(int(L/d) for d in ds));assert gcd(*A)==1 and len(set(A))==3 and all((L/d).denominator==1 for d in ds)
    X=sorted(int(v) for x in xs if x>O and (v:=(x-O)/L).denominator==1)
    Ys=[root(prod(1+a*x for a in A)) for x in X]
    assert all(y is not None and y.denominator==1 for y in Ys)
    return A,X
def blocks(path):
    a=label=None;points={};n=0
    for line in path.read_text().splitlines():
        if line.startswith('# a-invariants:'):
            if a is not None:yield label,a,points,n
            a=list(map(int,line.split('(')[1].split(')')[0].split(',')));points={};n=0
        elif line.startswith('# Cremona label:'):label=line.split()[-1]
        elif line.startswith('('):
            x,y=map(Q,line[1:-1].split(','));points[x]=view(a,x,y);n+=1
    if a is not None:yield label,a,points,n
def cremona(path):
    for line in path.open():
        label,ain,xs=line.split();A=json.loads(ain);raw=list(map(Q,json.loads(xs)));rs=minimal(A,raw)
        yield label,A,{x:Q(0) if x in rs else Q(1) for x in sorted(set(raw+rs))},len(raw)
def run(path,mode):
    st=Counter();models={};picks=[];mh={};bests={};totals=Counter()
    for label,a,pts,rows in (blocks(path) if mode=='S' else cremona(path)):
        st['curves']+=1;st['sourceRows']+=rows
        rs=sorted(x for x,Y in pts.items() if not Y)
        if len(rs)!=3:continue
        f=cubic(a);assert all(evaluate(f,x)==0 for x in rs)
        st['splitCurves']+=1;st['splitSourceCoordinates']+=len(pts)
        xs=set(pts)-set(rs);tr=close_tors(rs,xs);st['newTorsionCoordinates']+=len(tr)-len(xs)
        # The three two-torsion translations encode all choices of projective branch pole.
        for orig,available,keys in [('listed',xs,xs),('torsionClosure',tr,tr)]:
            for O in sorted(z for z in keys if z>rs[-1]):
                A,X=fiber(rs,O,available);K=(orig,A);B=set(X)
                if K in models:assert models[K]==B or orig=='torsionClosure'
                models.setdefault(K,set()).update(B)
                st[orig+'Origins']+=1;st[orig+'Marks']+=len(X)
                h=len(X);totals[orig+str(h)]+=1
                if h>mh.get(orig,-1):
                    mh[orig]=h;bests[orig]=dict(label=label,a=a,O=str(O),roots=list(map(str,rs)),A=A,X=X)
                if h>=4:picks.append(dict(pool=orig,label=label,a=a,O=str(O),roots=list(map(str,rs)),A=A,X=X))
    union=[dict(A=k[1],pool=k[0],X=sorted(v)) for k,v in models.items() if len(v)>=4]
    # A union between distinct realizations of the same integer model is always valid.
    mix={}
    for (_,A),v in models.items():mix.setdefault(A,set()).update(v)
    for A,xs in mix.items():assert all(root(prod(1+a*x for a in A)) is not None for x in xs)
    return dict(sourceSha256=sha256(path.read_bytes()).hexdigest(),mode=mode,stats=dict(st),hist=dict(sorted(totals.items())),distinctModels=len(mix),best=bests,atLeastFour=picks,unionAtLeastFour=union,combinedAtLeastFour=[dict(A=A,X=sorted(x)) for A,x in mix.items() if len(x)>=4],maximumCombined=max(map(len,mix.values()),default=0))
if __name__=='__main__':
    import sys
    p=Path(sys.argv[1]);print(json.dumps(run(p,sys.argv[2]),separators=(',',':')))
