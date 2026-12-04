"""Exact global distance strata for A+tB, A a doubled Harborth motif,
B any fixed equilateral triangle. Base field Q(sqrt(3)), ring Z[sqrt(3)].
The physical embedding takes the positive square root of three.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from math import gcd,isqrt
from pathlib import Path
import argparse,json,sys

Z=(0,0);ONE=(1,0)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,n):return n*a[0],n*a[1]
def conj(a):return a[0],-a[1]
def norm(a):return a[0]*a[0]-3*a[1]*a[1]
def sign(a):
    u,v=a
    if not v:return (u>0)-(u<0)
    if not u or (u>0)==(v>0):return 1 if v>0 else -1
    g=norm(a);assert g;return (1 if u>0 else -1)*(1 if g>0 else -1)
def root(a):
    n=norm(a)
    if n<0:return None
    h=isqrt(n)
    if h*h!=n:return None
    for N in (h,-h):
        u2=a[0]+N
        if u2<0 or u2%2:continue
        u=isqrt(u2//2)
        if u*u*2!=u2:continue
        if u:
            if a[1]%(2*u):continue
            s=(u,a[1]//(2*u))
        else:
            if a[1] or a[0]<0 or a[0]%3:continue
            s=(0,isqrt(a[0]//3))
        if mul(s,s)==a:return s
    return None

def complex_sub(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
def complex_dot(a,b):return add(mul(a[0],b[0]),mul(a[1],b[1]))
def area2(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def norm2(a):return complex_dot(a,a)
def turn(a):return neg(a[1]),a[0]
q=(2,0);s=(-1,1)
A=[(q,Z),(Z,q),(neg(q),Z),(Z,neg(q))]+[(scale(s,i),scale(s,j)) for i,j in product((-1,1),repeat=2)]
B=[(Z,Z),(q,Z),((1,0),(0,1))];SITES=tuple(product(range(8),range(3)));PAIRS=tuple(combinations(range(4),2))
@lru_cache(None)
def difference(p,q):return complex_sub(A[p[0]],A[q[0]]),complex_sub(B[p[1]],B[q[1]])
@lru_cache(None)
def squared(p,q):
    a,b=difference(p,q);return norm2(a),scale(complex_dot(a,b),2),scale(area2(a,b),-2),norm2(b)
@lru_cache(None)
def area(p,q,r):
    a,b=difference(p,r);c,d=difference(q,r)
    return area2(a,c),add(area2(a,d),area2(b,c)),add(area2(a,turn(d)),area2(turn(b),c)),area2(b,d)

def proj(v):
    pivot=next((x for x in v if x!=Z),None)
    if pivot is None:return tuple(v)
    w=[mul(k,conj(pivot)) for k in v];g=gcd(*(x for e in w for x in e))
    if norm(pivot)<0:g=-g
    return tuple((x//g,y//g) for x,y in w)
def normal(a,b):return proj(tuple(sub(x,y) for x,y in zip(a,b)))
def wedge(e,f):return proj(tuple(sub(mul(e[i],f[j]),mul(e[j],f[i])) for i,j in PAIRS))
def dot(a,b):
    x=Z
    for c,d in zip(a,b):x=add(x,mul(c,d))
    return x

def line(W):
    w01,w02,w03,w12,w13,w23=W
    if w12!=Z:P=(w12,neg(w02),w01,Z);Q=(Z,w23,neg(w13),w12)
    elif w13!=Z:P=(w13,neg(w03),Z,w01);Q=(Z,neg(w23),w13,neg(w12))
    elif w23!=Z:P=(w23,Z,neg(w03),w02);Q=(Z,w23,neg(w13),w12)
    else:return 'empty_affine',()
    P=proj(P);Q=proj(Q)
    d,x,y,r=P;_,u,v,s=Q
    a=norm2((u,v));b=sub(scale(complex_dot((x,y),(u,v)),2),mul(s,d));c=sub(norm2((x,y)),mul(r,d))
    def rational(x,y):return proj(tuple(add(mul(y,p),mul(x,q)) for p,q in zip(P,Q)))
    if a==Z:
        assert b!=Z
        return 'linear_K',(rational(neg(c),b),)
    assert sign(a)>0
    disc=sub(mul(b,b),scale(mul(a,c),4))
    if sign(disc)<0:return 'nonreal',()
    droot=root(disc)
    if droot is None:return 'quadratic_extension',(P,Q)
    return 'quadratic_K',tuple({rational(add(neg(b),q),scale(a,2)) for q in (droot,neg(droot))})
def rank1(e):
    p=next(i for i in range(4) if e[i]!=Z);out=[]
    for k in range(4):
        if p==k:continue
        v=[Z]*4;v[p]=neg(e[k]);v[k]=e[p];out.append(proj(v))
    return out

def flat(rows):return tuple(t for r in rows for q in r for t in q)

def build(summary):
    forms=sorted({squared(p,q) for p,q in combinations(SITES,2)})
    areas=sorted({proj(area(p,q,r)) for p,q,r in combinations(SITES,3)})
    ix={v:i for i,v in enumerate(forms)};it={v:i for i,v in enumerate(areas)}
    assert len(forms)==53
    print(len(forms),len(areas))
    for f in forms+areas:print(*flat((f,)))
    print(*(ix[squared(p,q)] for p,q in combinations(SITES,2)))
    print(*(it[proj(area(p,q,r))] for p,q,r in combinations(SITES,3)))
    basis=tuple(tuple(ONE if i==j else Z for j in range(4)) for i in range(4));print(4,*flat(basis))
    normals={normal(p,q) for p,q in combinations(forms,2)}
    eq=sorted(h for h in normals if any(k!=Z for k in h[1:]))
    qpoints=set();seen=set();counts=Counter()
    for p,q in combinations(SITES,2):
        a,b=difference(p,q)
        if b==(Z,Z):continue
        # t=-a/b. The imaginary part of a*conj(b) is -det(a,b).
        qpoints.add(proj((norm2(b),neg(complex_dot(a,b)),area2(a,b),norm2(a))))
    dup=len(qpoints)
    for j,e in enumerate(eq):
        print(3,*flat(rank1(e)))
        for f in eq[:j]:
            W=wedge(e,f);key=flat((W,))
            if key in seen:continue
            assert any(key);seen.add(key);typ,data=line(W);counts[typ]+=1
            if typ=='quadratic_extension':
                P,Q=data;assert dot(e,P)==dot(f,P)==dot(e,Q)==dot(f,Q)==Z
                print(2,*flat(data))
            elif typ in ('linear_K','quadratic_K'):
                for h in data:assert dot(e,h)==dot(f,h)==Z and sub(norm2(h[1:3]),mul(h[0],h[3]))==Z
                qpoints.update(data)
    for h in sorted(qpoints):print(1,*flat((h,)))
    summary.write_text(json.dumps({'labels':len(SITES),'formal_distances':len(forms),'area_profiles':len(areas),'rank0':1,
        'global_collision_planes':len(eq),'two_plane_spaces':len(seen),'branches':dict(counts),'distinct_K_parameters':len(qpoints),
        'duplicate_parameters':dup,'total_strata':1+len(eq)+counts['quadratic_extension']+len(qpoints)},indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--summary',type=Path,required=True);args=p.parse_args();build(args.summary)
