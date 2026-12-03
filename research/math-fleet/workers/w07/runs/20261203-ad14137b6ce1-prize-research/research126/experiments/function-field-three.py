"""Exact rank>=3 K5 search with two fixed finite Q(t) prime polynomials.

Normalize one edge of a rank-three four-cycle to 1. Positive edges and
nondegenerate matching identities bound each edge-ratio degree by 3(s-2),
where s is the number of geometric places, including infinity. By default
the finite polynomials are t and t-1. Pass --quadratic=a,b for t and
t^2+bt+a. --ignore-signs also counts indefinite bounded-height K5s.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
import json

import sys
options=[s for s in sys.argv[1:] if s.startswith('--quadratic=')]
Q=tuple(map(int,options[0].split('=')[1].split(',')))+(1,) if options else (-1,1)
D=3*(len(Q)-1)
LEN=3*D+1
G=len(Q)-1
if G==2:
    from math import isqrt
    disc=Q[1]**2-4*Q[0]
    assert disc<0 or isqrt(disc)**2!=disc

def samples():
    if G==1:return [-1,F(1,2),2]
    if disc<0:return [-1,1]
    import sympy as sp
    t=sp.Symbol('t');r=sp.Poly(t*(t*t+Q[1]*t+Q[0]),t).intervals(eps=sp.Rational(1,1000))
    out=[r[0][0][0]-1]+[(a[0][1]+b[0][0])/2 for a,b in zip(r,r[1:])]+[r[-1][0][1]+1]
    return [F(x) for x in out]

TS=samples()

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(c,a):return tuple(x*c for x in a)
def phi(a,t):
    val=0
    for v in reversed(a):val=val*t+v
    return val

def lin_solve(columns,target):
    """Unique coefficients for independent columns, or None."""
    if not columns:return () if not any(target) else None
    if len(columns)==2:
        a,b=columns;i=next(i for i,x in enumerate(a) if x)
        j=next((j for j in range(LEN) if a[i]*b[j]!=a[j]*b[i]),None)
        if j is None:return None
        det=a[i]*b[j]-a[j]*b[i]
        x=target[i]*b[j]-target[j]*b[i];y=a[i]*target[j]-a[j]*target[i]
        if any(x*u+y*v!=det*w for u,v,w in zip(a,b,target)):return None
        return F(x,det),F(y,det)
    rows=[list(r) for r in zip(*columns,target)]
    m=len(columns)
    for i in range(m):
        k=next((j for j in range(i,LEN) if rows[j][i]),None)
        if k is None:return None
        rows[i],rows[k]=rows[k],rows[i];pivot=rows[i][i]
        rows[i]=[F(x,pivot) for x in rows[i]]
        for j in range(LEN):
            if j!=i and rows[j][i]:
                rows[j]=list(sub(rows[j],mul(rows[j][i],rows[i])))
    if any(row[-1] for row in rows[m:]):return None
    return tuple(row[-1] for row in rows[:m])

def line(a):
    p=next(x for x in a if x)
    return tuple(F(x,p) for x in a)

def plane(a,b):
    k=next(j for j,x in enumerate(a) if x);v=sub(mul(a[k],b),mul(b[k],a))
    if not any(v):return None
    v=line(v);j=next(j for j,x in enumerate(v) if x)
    return tuple(sorted([line(sub(a,mul(a[j],v))),v]))

def shapes():
    out=[]
    for e,f in product(range(-D,D+1),range(-D//G,D//G+1)):
        if max(max(e,0)+G*max(f,0),-min(e,0)-G*min(f,0))>D:continue
        r=[1]
        for _ in range(D//G+f):
            v=[0]*(len(r)+G)
            for i,a in enumerate(r):
                for j,b in enumerate(Q):v[i+j]+=a*b
            r=v
        p=[0]*LEN;p[D+e:D+e+len(r)]=r
        out.append(((e,f),tuple(p)))
    return dict(out)

S=shapes();one=S[0,0];Mon=list(S.values());Mlines={line(m) for m in Mon}

def circle_seeds(algebraic=False):
    pivot=next(i for i,x in enumerate(one) if x)
    proj=[sub(mul(one[pivot],m),mul(m[pivot],one)) for m in Mon]
    planes=defaultdict(set)
    for i,j in combinations([i for i in range(len(proj)) if any(proj[i])],2):
        p=plane(proj[i],proj[j]);
        if p:planes[p].update([i,j])
    triples={tr for s in planes.values() for tr in combinations(sorted(s),3)}
    for tr in sorted(triples):
        q=[Mon[i] for i in tr];c=lin_solve(q,one)
        if not c or not all(c):continue
        signed=[mul(x,v) for x,v in zip(c,q)]
        for i in range(3):
            # one + z = x + y; fix entry one (=a+c).
            z=mul(-1,signed[i]);x,y=[v for j,v in enumerate(signed) if j!=i]
            ts=[t for t in TS if all(phi(m,t)*phi(one,t)>0 for m in [z,x,y])]
            if ts or algebraic:yield one,z,x,y,ts

def decompositions(T):
    """For E+F=T, enumerate diff=E-F (one per orientation), or a free line."""
    out=set()
    for m,n in combinations(Mon,2):
        c=lin_solve([m,n],T)
        if c and all(c):
            d=sub(mul(c[0],m),mul(c[1],n));out.update((d,mul(-1,d)))
    return sorted(out), line(T) in Mlines

from functools import lru_cache
decompositions=lru_cache(None)(decompositions)

def choices(T):
    ct,free=decompositions(T)
    return [(c,False) for c in ct]+([(T,True)] if free else [])

def specializations(vs):
    """Exact positivity via rational samples separated by roots of numerator product."""
    import sympy as sp
    t=sp.Symbol('t');pol=sp.prod(sp.Poly.from_list(list(reversed(a)),t).as_expr() for a in vs)
    # Include the roots of the common denominator.
    bounds=sp.Poly(pol*t*sum(b*t**j for j,b in enumerate(Q)),t).sqf_part().intervals(eps=sp.Rational(1,10000))
    regions=[(None,bounds[0][0][0])]+[(l[0][1],r[0][0]) for l,r in zip(bounds,bounds[1:])]+[(bounds[-1][0][1],None)]
    for a,b in regions:
        r=b-1 if a is None else a+1 if b is None else (a+b)/2
        if all(phi(v,r)*phi(one,r)>0 for v in vs):return str(r)
    return None

def run(algebraic=False):
    seeds=0;admissible=0;positive=0;examples=[];opposite=0;zero_cases=0
    for ac,bd,ad,bc,ts in circle_seeds(algebraic):
        seeds+=1;T=add(ac,bd);U=sub(ac,bc);V=sub(ac,ad)
        # T,U,V are independent, since four normalized C4 terms span rank 3.
        assert lin_solve([T,U,V],T)
        for xs in product(choices(T),choices(U),choices(V)):
            # Z=s_ab-s_cd, A=s_ae+s_be, B=s_ce+s_de, with Z-A+B=0.
            var=[(i,mul(sign,v)) for i,((v,free),sign) in enumerate(zip(xs,[1,-1,1])) if free]
            target=(0,)*LEN
            for (v,free),sign in zip(xs,[1,-1,1]):
                if not free:target=sub(target,mul(sign,v))
            sol=lin_solve([v for i,v in var],target)
            if sol is None:continue
            vals=[v for v,_ in xs]
            for (i,_),c in zip(var,sol):vals[i]=mul(c,vals[i])
            Z,A,B=vals;X=mul(F(1,2),add(T,Z));Y=sub(T,X)
            a=mul(F(1,2),add(X,U));b=sub(X,a);c=mul(F(1,2),add(Y,V));d=sub(Y,c);e=mul(F(1,2),sub(A,X));verts=[a,b,c,d,e]
            if len(set(verts))<5:continue
            edges=[add(g,h) for g,h in combinations(verts,2)]
            if not all(any(v) and line(v) in Mlines for v in edges):continue
            if not algebraic and not any(all(phi(m,t)*phi(one,t)>0 for m in edges) for t in ts):continue
            admissible+=1
            pair_opposed=any(line(v)==line(w) and next(x for x in v if x)*next(x for x in w if x)<0 for v,w in combinations(edges,2))
            if pair_opposed:opposite+=1
            if not all(any(v) for v in verts):zero_cases+=1;continue
            if algebraic:
                if len(examples)<3:examples.append(dict(numeratorCoeffs=[[str(x) for x in w] for w in verts]))
                continue
            t=specializations(verts)
            if t is None:continue
            positive+=1
            if len(examples)<3:
                examples.append(dict(t=t,numeratorCoeffs=[[str(x) for x in v] for v in verts]))
    print(json.dumps(dict(algebraic=algebraic,finitePrimePolynomialsAscending=[[0,1],Q],geometricPlaceCount=G+2,ratioHeight=D,shapes=len(S),cycleSeeds=seeds,K5OrientationsBeforeVertexTest=admissible,opposedProportionalEdgePair=opposite,K5WithZeroVertex=zero_cases,positiveVertexK5Orientations=None if algebraic else positive,examples=examples)))
if __name__=='__main__':
    import sys
    run('--ignore-signs' in sys.argv)
