"""Exact double-hexagon search, all masks invariant under simultaneous C3 rotation.
Each mask is a union of orbits. Radial coordinate and rotation are arbitrary.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from math import gcd,isqrt
import json
from triangle_hexagon import U,add,sub,mul,norm,det,conj

IJ=tuple(combinations(range(4),2))
SITES=tuple(product(range(6),repeat=2))
O=tuple(tuple((((i+2*k)%6,(j+2*k)%6)) for k in range(3)) for i in range(2) for j in range(6))
INDEX={p:i for i,o in enumerate(O) for p in o}

def normalize(v):
    g=gcd(*v)
    if not g:return v
    if next(i for i in v if i)<0:g=-g
    return tuple(i//g for i in v)

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub4(a,b):return a[0]-b[0],a[1]-b[1],a[2]-b[2],a[3]-b[3]
@lru_cache(None)
def wedge(a,b):return tuple(a[i]*b[j]-a[j]*b[i] for i,j in IJ)

def symmetries():
    group=set()
    for i,j,sign,sw in product(range(6),range(6),(1,-1),(False,True)):
        g=[]
        for o in O:
            u,v=o[0]
            if sw:u,v=v,u
            g.append(INDEX[((i+sign*u)%6,(j+sign*v)%6)])
        group.add(tuple(g))
    return sorted(group)

def classes():
    group=symmetries(); seen=set()
    for mask in range(1<<12):
        if mask.bit_count()<6 or mask in seen:continue
        sel=[i for i in range(12) if mask&(1<<i)]
        orbit={sum(1<<g[i] for i in sel) for g in group}
        seen.update(orbit)
        yield mask,len(orbit)

@lru_cache(None)
def difference(p,q):return sub(U[p[0]],U[q[0]]),sub(U[p[1]],U[q[1]])
@lru_cache(None)
def squared(p,q):
    a,b=difference(p,q)
    u,v=mul(conj(a),b)
    return norm(a),2*u+v,u-v,norm(b)
@lru_cache(None)
def triple(p,q,s):
    a,b=difference(p,s);c,d=difference(q,s)
    rho=(0,1)
    return det(a,c),det(a,d)+det(b,c),det(a,mul(rho,d))+det(mul(rho,b),c),det(b,d)

@lru_cache(None)
def normal(a,b):return normalize(sub4(a,b))

def distinct_reps(D,key,n):
    seen=set();out=[]
    for v in D:
        a=key(v)
        if a not in seen:
            seen.add(a);out.append(v)
            if len(out)==n:break
    return out

def linekey(h,k):return normalize(wedge(h,k))
@lru_cache(None)
def line(W):
    # Plucker minors for the row space of two collision equations.
    w01,w02,w03,w12,w13,w23=W
    if w12:
        P=(w12,-w02,w01,0); Q=(0,w23,-w13,w12)
    elif w13:
        P=(w13,-w03,0,w01); Q=(0,-w23,w13,-w12)
    elif w23:
        P=(w23,0,-w03,w02); Q=(0,w23,-w13,w12)
    else:return None
    # P+TQ has homogeneous coordinate P[0].
    d,x,y,r=P;_,u,v,s=Q
    A=u*u+u*v+v*v
    B=2*x*u+x*v+y*u+2*y*v-s*d
    C=x*x+x*y+y*y-r*d
    def rational(a,b):return normalize((d*b,x*b+u*a,y*b+v*a,r*b+s*a))
    if not A:
        assert B
        return 'Q',(rational(-C,B),)
    disc=B*B-4*A*C
    if disc<0:return None
    rd=isqrt(disc)
    if rd*rd==disc:return 'Q',tuple({rational(-B+g,2*A) for g in (rd,-rd)})
    return 'I',(P,Q)

@lru_cache(None)
def duplicate_points():
    zero=(0,0)
    out=set()
    for p,q in combinations(SITES,2):
        a,b=difference(p,q)
        if b==zero:continue
        s=norm(b);u,v=mul(a,conj(b));out.add(normalize((s,-u,-v,norm(a))))
    return sorted(out)

def exact_rational(sites,P):
    d,x,y,_=P
    z=[add((d*U[i][0],d*U[i][1]),mul((x,y),U[j])) for i,j in sites]
    pts=sorted(set(z))
    dists={norm(sub(a,b)) for a,b in combinations(pts,2)}
    if len(pts)<16 or len(dists)>=len(pts)//2:return None
    if any(not det(sub(a,c),sub(b,c)) for a,b,c in combinations(pts,3)):return None
    return {'N':len(pts),'distances':len(dists),'parameter':P,'scaled_points':pts}

def run(mask,orbit):
    sites=sorted(p for i,o in enumerate(O) if mask&(1<<i) for p in o)
    H=len(sites)//2-1
    D=sorted({squared(p,q) for p,q in combinations(sites,2)})
    assert len(D)>H
    # Deterministic spread through the sorted coefficient list.
    step=next(k for k in range(len(D)//2,len(D)) if gcd(k,len(D))==1)
    D=[D[(k*step)%len(D)] for k in range(len(D))]
    Ts=None
    def collinear_irr(P,Q):
        nonlocal Ts
        if Ts is None:Ts={triple(p,q,s) for p,q,s in combinations(sites,3)}
        return any(not dot(t,P) and not dot(t,Q) for t in Ts)
    result=[];rational=set(duplicate_points()); seen=set(); stats=Counter()
    E={normal(a,b) for a,b in combinations(D[:H+1],2)}
    for e in E:
        if not any(e[1:]):continue
        reps=distinct_reps(D,lambda x:wedge(x,e),H+1)
        if len(reps)<=H:
            result.append({'unresolved_rank1':e});continue
        for a,b in combinations(reps,2):
            f=normal(a,b);W=linekey(e,f)
            if W in seen:continue
            seen.add(W);out=line(W)
            if out is None:continue
            tag,pts=out
            if tag=='Q':rational.update(pts);continue
            P,Q=pts
            assert dot(e,P)==dot(e,Q)==dot(f,P)==dot(f,Q)==0
            forms=distinct_reps(D,lambda d:(dot(d,P),dot(d,Q)),H+1)
            if len(forms)>H:stats['irr_above_threshold']+=1
            elif collinear_irr(P,Q):stats['irr_collinear']+=1
            else:result.append({'irrational_witness':(P,Q),'distances':len(forms)})
    for p in rational:
        d=exact_rational(sites,p)
        if d:result.append(d)
    return {'mask':mask,'orbit_size':orbit,'labels':len(sites),'formal_distances':len(D),
        'tested_rank2_lines':len(seen),'rational_parameters':len(rational),**stats,'outstanding':result}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--max-classes',type=int)
    parser.add_argument('--list',action='store_true');o=parser.parse_args()
    cases=list(classes())
    if o.list:print(len(cases),Counter(i.bit_count() for i,j in cases));raise SystemExit
    for case in cases[:o.max_classes]:print(json.dumps(run(*case)),flush=True)
