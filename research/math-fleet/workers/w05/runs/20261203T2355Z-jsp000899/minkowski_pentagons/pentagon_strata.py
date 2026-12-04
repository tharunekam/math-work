"""Enumerate every global distance-equality stratum on U5+tU5.
An integral pair (a,b) represents a+b*T, T=2*cos(2*pi/5)=(sqrt(5)-1)/2.
All rowspace arithmetic is projective over K=Q(T). Quadratic roots are
classified using the embedding T>0, not its algebraic conjugate.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
import argparse
import json
from math import gcd,isqrt
from pathlib import Path
import sys

Z=(0,0);ONE=(1,0);T=(0,1)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]+a[1]*b[1], a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
def tau(a):return a[1],a[0]-a[1]
def scale(a,k):return a[0]*k,a[1]*k
def conj(a):return a[0]-a[1],-a[1]
def fnorm(a):return a[0]*a[0]-a[0]*a[1]-a[1]*a[1]
def sign(a):
    u,v=2*a[0]-a[1],a[1]
    if not v:return (u>0)-(u<0)
    if not u or (u>0)==(v>0):return 1 if v>0 else -1
    g=u*u-5*v*v
    assert g
    return (1 if u>0 else -1)*(1 if g>0 else -1)

def sqrt_in_field(a):
    if a==Z:return Z
    n=fnorm(a)
    if n<0:return None
    q=isqrt(n)
    if q*q!=n:return None
    for h in {q,-q}:
        t2=2*a[0]-a[1]+2*h
        if t2<0:continue
        tr=isqrt(t2)
        if tr*tr!=t2:continue
        if tr:
            if a[1]%tr:continue
            v=a[1]//tr
            if (tr+v)%2:continue
            s=((tr+v)//2,v)
        else:
            if a[1] or a[0]<0 or a[0]%5:continue
            u=isqrt(a[0]//5);s=(u,2*u)
        if mul(s,s)==a:return s
    return None

# Complex elements u+v*zeta where zeta^2=T*zeta-1.
def zsub(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
def zmul(a,b):
    bd=mul(a[1],b[1]);return sub(mul(a[0],b[0]),bd),add(add(mul(a[0],b[1]),mul(a[1],b[0])),tau(bd))
def zconj(a):return add(a[0],tau(a[1])),neg(a[1])
def znorm(a):return add(add(mul(a[0],a[0]),mul(a[1],a[1])),tau(mul(a[0],a[1])))
def zdet(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def zeta_times(a):return neg(a[1]),add(a[0],tau(a[1]))

U=[(ONE,Z)]
for j in range(4):U.append(zeta_times(U[-1]))
assert zeta_times(U[-1])==U[0] and len(set(U))==5
SITES=tuple(product(range(5),repeat=2));IJ=tuple(combinations(range(4),2))
@lru_cache(None)
def difference(p,q):return zsub(U[p[0]],U[q[0]]),zsub(U[p[1]],U[q[1]])
@lru_cache(None)
def squared(p,q):
    a,b=difference(p,q);u,v=zmul(zconj(a),b)
    return znorm(a),add(scale(u,2),tau(v)),sub(tau(u),add(v,tau(v))),znorm(b)
@lru_cache(None)
def area(p,q,s):
    a,b=difference(p,s);c,d=difference(q,s)
    return zdet(a,c),add(zdet(a,d),zdet(b,c)),add(zdet(a,zeta_times(d)),zdet(zeta_times(b),c)),zdet(b,d)

def projective(v):
    # Multiply by conj(pivot), making a rational pivot, then rationally
    # primitive-normalize. Equivalent K-projective vectors give identical keys.
    t=next((a for a in v if a!=Z),None)
    if t is None:return tuple(v)
    num=[mul(k,conj(t)) for k in v];g=gcd(*(x for p in num for x in p))
    if fnorm(t)<0:g=-g
    return tuple((x//g,y//g) for x,y in num)

def normal(a,b):return projective(tuple(sub(x,y) for x,y in zip(a,b)))
def wedge(h,k):return projective(tuple(sub(mul(h[i],k[j]),mul(h[j],k[i])) for i,j in IJ))
def dot(a,b):
    v=Z
    for x,y in zip(a,b):v=add(v,mul(x,y))
    return v

def line(W):
    w01,w02,w03,w12,w13,w23=W
    if w12!=Z:P=(w12,neg(w02),w01,Z);Q=(Z,w23,neg(w13),w12)
    elif w13!=Z:P=(w13,neg(w03),Z,w01);Q=(Z,neg(w23),w13,neg(w12))
    elif w23!=Z:P=(w23,Z,neg(w03),w02);Q=(Z,w23,neg(w13),w12)
    else:return 'empty_affine',()
    P=projective(P);Q=projective(Q)
    d,x,y,r=P;_,u,v,s=Q
    A=znorm((u,v))
    B=sub(add(scale(add(mul(x,u),mul(y,v)),2),tau(add(mul(x,v),mul(y,u)))),mul(s,d))
    C=sub(znorm((x,y)),mul(r,d))
    def point(a,b):return projective(tuple(add(mul(b,p),mul(a,q)) for p,q in zip(P,Q)))
    if A==Z:
        assert B!=Z
        return 'linear_K',(point(neg(C),B),)
    assert sign(A)>0
    disc=sub(mul(B,B),scale(mul(A,C),4))
    if sign(disc)<0:return 'negative_discriminant',()
    droot=sqrt_in_field(disc)
    if droot is None:return 'quadratic_extension',(P,Q)
    return 'quadratic_K',tuple({point(add(neg(B),r0),scale(A,2)) for r0 in (droot,neg(droot))})

def rank1(E):
    i=next(k for k in range(4) if E[k]!=Z);out=[]
    for j in range(4):
        if j==i:continue
        v=[Z]*4;v[j]=E[i];v[i]=neg(E[j]);out.append(projective(v))
    return tuple(out)

def flats(rows):return tuple(z for r in rows for a in r for z in a)

def build(out,stats):
    fs=sorted({squared(p,q) for p,q in combinations(SITES,2)});ix={f:i for i,f in enumerate(fs)}
    ts=sorted({projective(area(p,q,r)) for p,q,r in combinations(SITES,3)});it={t:i for i,t in enumerate(ts)}
    print(len(fs),len(ts),file=out)
    for f in fs+ts:print(*flats((f,)),file=out)
    print(*(ix[squared(p,q)] for p,q in combinations(SITES,2)),file=out)
    print(*(it[projective(area(p,q,r))] for p,q,r in combinations(SITES,3)),file=out)
    I=tuple(tuple(ONE if i==j else Z for j in range(4)) for i in range(4));print(4,*flats(I),file=out)
    E0={normal(a,b) for a,b in combinations(fs,2)};E=sorted(e for e in E0 if any(k!=Z for k in e[1:]))
    qpoints=set()
    for p,q in combinations(SITES,2):
        a,b=difference(p,q)
        if b==(Z,Z):continue
        u,v=zmul(a,zconj(b));qpoints.add(projective((znorm(b),neg(u),neg(v),znorm(a))))
    dup=len(qpoints);seen=set();count=Counter()
    for i,e in enumerate(E):
        print(3,*flats(rank1(e)),file=out)
        for f in E[:i]:
            W=wedge(e,f)
            if W in seen:continue
            assert any(k!=Z for k in W);seen.add(W)
            case,data=line(W);count[case]+=1
            if case=='quadratic_extension':
                P,Q=data
                assert dot(e,P)==dot(e,Q)==dot(f,P)==dot(f,Q)==Z
                print(2,*flats(data),file=out)
            elif case in ('linear_K','quadratic_K'):
                for h in data:
                    assert dot(e,h)==dot(f,h)==Z and sub(znorm(h[1:3]),mul(h[0],h[3]))==Z
                qpoints.update(data)
    for p in sorted(qpoints):print(1,*flats((p,)),file=out)
    report={'labels':len(SITES),'formal_distances':len(fs),'area_profiles':len(ts),'rank_zero':1,'nonconstant_collision_planes':len(E),
        'two_plane_rowspaces':len(seen),'case_counts':dict(count),'duplicate_parameters':dup,'distinct_K_rational_parameters':len(qpoints),
        'total_strata':1+len(E)+count['quadratic_extension']+len(qpoints)}
    stats.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--stats',type=Path,required=True);a=p.parse_args()
    build(sys.stdout,a.stats)
