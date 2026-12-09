#!/usr/bin/env python3
"""Exact finite checks for CoefficientBoxCycleCompression.md; not a Lean verdict."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, lcm, prod
from random import Random
import json

PRIMES = (2, 3, 5, 7, 11, 13)


def rref(rows, width, p=None):
    a = [[Fraction(x) if p is None else x % p for x in row] for row in rows if any(row)]
    piv = []
    for j in range(width):
        i = next((i for i in range(len(piv), len(a)) if a[i][j]), None)
        if i is None:
            continue
        k = len(piv)
        a[k], a[i] = a[i], a[k]
        z = a[k][j]
        a[k] = [x / z for x in a[k]] if p is None else [(x * pow(z, -1, p)) % p for x in a[k]]
        for i in range(len(a)):
            if i == k or not a[i][j]:
                continue
            z = a[i][j]
            a[i] = [x - z*y for x, y in zip(a[i], a[k])]
            if p is not None:
                a[i] = [x % p for x in a[i]]
        piv.append(j)
        if len(piv) == len(a):
            break
    return a[:len(piv)], piv


def determinant(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * determinant([row[:j] + row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]) if x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def project(v, rr, piv, p):
    v = [x % p for x in v]
    for row, j in zip(rr, piv):
        z = v[j]
        v = [(x-z*y) % p for x, y in zip(v, row)]
    return tuple(x for j, x in enumerate(v) if j not in piv)


def normal(v, p):
    x = next((x for x in v if x), 0)
    return tuple(y*pow(x, -1, p) % p for y in v) if x else None


def mu_bound(sides, t, p):
    h = len(sides)
    return max(prod(B if j in J else (B+p-1)//p for j, B in enumerate(sides))
               for r in range(min(h, t)+1) for J in combinations(range(h), r))


def audit_family(b, B, vv, starts, k, rng, c):
    width, m = len(b), len(vv)
    h = width-1
    dd = [dot(b, v) for v in vv]
    assert len(set(dd)) == m and min(dd)>0
    rows = [[a+j*d for j in range(k)] for a,d in zip(starts,dd)]
    A = set().union(*map(set, rows)); s = len(A)
    graph = defaultdict(list); edges=[]
    for v,row in zip(vv, rows):
        for x,y in zip(row,row[1:]):
            edges.append((x,y,v)); graph[x].append((y,v)); graph[y].append((x,tuple(-z for z in v)))
    F={}
    for a in sorted(A):
        if a in F: continue
        F[a]=(0,)*width; q=deque([a])
        while q:
            x=q.popleft()
            for y,v in graph[x]:
                if y not in F:
                    F[y]=tuple(u+w for u,w in zip(F[x],v)); q.append(y)
    cycles=set()
    for x,y,v in edges:
        z=sub(sub(F[y],F[x]),v)
        assert dot(b,z)==0 and max(map(abs,z))<=s*B
        if s<m: assert max(map(abs,z))<=m*B
        if any(z): cycles.add(z)
        c['cycle_edges']+=1
    basis=[]
    for z in sorted(cycles):
        if len(rref(basis+[z],width)[1])>len(basis): basis.append(z)
    rr,piv=rref(basis,width); r=len(piv)
    assert r==len(rref(sorted(cycles),width)[1])<=h
    c['families']+=1; c['rank_histogram'][str(r)]+=1
    c['deficient_families']+=s<m
    c['nonhorizontal_cycle_families']+=any(z[0] for z in cycles)
    minors=[]
    for v in vv:
        assert len(rref(basis+[v],width)[1])==r+1
        H=next(abs(z) for J in combinations(range(width),r+1)
               if (z:=determinant([[row[j] for j in J] for row in basis+[v]])))
        assert 1<=H<=factorial(r+1)*(s*B)**r*B
        minors.append(H); c['nonzero_augmented_minors']+=1
    for p in PRIMES:
        rp,pp=rref(sorted(cycles),width,p)
        assert len(pp)<=r
        Q={x:project(v,rp,pp,p) for x,v in F.items()}
        dirs=[project(v,rp,pp,p) for v in vv]
        multiplicity=Counter(normal(v,p) for v in dirs if any(v))
        bound=B**len(pp)*((B+p-1)//p)**(h-len(pp))
        assert max(multiplicity.values(),default=0)<=bound
        c['projective_fibre_checks']+=len(multiplicity)
        for row,v,H in zip(rows,dirs,minors):
            if H%p: assert any(v)
            else: c['exceptional_minor_divisibilities']+=1
            c['minor_prime_checks']+=1
            for j,x in enumerate(row):
                assert Q[x]==tuple((u+j*z)%p for u,z in zip(Q[row[0]],v))
                c['quotient_site_checks']+=1
            if any(v) and k>=p:
                assert len({Q[x] for x in row[:p]})==p
                c['full_line_checks']+=1
        if k>=p:
            assert len(set(Q.values()))*2**(h+3)*factorial(h+1)>=p*len(multiplicity)
            c['finite_direction_bound_checks']+=1
    # Independent determinant-scaled rational nullspace basis, then grid avoidance.
    free=[j for j in range(width) if j not in piv]; nb=[]
    for j in free:
        v=[Fraction(0)]*width; v[j]=Fraction(1)
        for row,i in zip(rr,piv): v[i]=-row[j]
        D=lcm(*(x.denominator for x in v)); nb.append([int(D*x) for x in v])
    H=factorial(h+1)*(s*B)**h
    assert all(max(map(abs,v))<=H for v in nb)
    for _ in range(2000):
        lam=[rng.randrange(m*m+1) for _ in nb]
        bp=[sum(a*v[j] for a,v in zip(lam,nb)) for j in range(width)]
        dp=[dot(bp,v) for v in vv]
        if all(dp) and len(set(map(abs,dp)))==m: break
    else: raise AssertionError('grid search failed')
    assert max(map(abs,bp))<=width*m*m*H
    assert max(map(abs,dp))<=width**2*B*m*m*H
    P={x:dot(bp,v) for x,v in F.items()}
    assert len(set(P.values()))<=s
    for d,row in zip(dp,rows):
        for j,x in enumerate(row):
            assert P[x]==P[row[0]]+j*d
            c['integer_compression_checks']+=1
    c['compressed_families']+=1


def run():
    rng=Random(7119061559)
    c=Counter(); c['rank_histogram']=Counter()
    for h in range(1,5):
        for _ in range(32):
            B=rng.randrange(2,6); width=h+1
            mode=rng.randrange(4)
            if mode==0:
                T=2*B**(h+1)+3; b=[T**j for j in range(width)]
            elif mode==1:
                b=[1]+[rng.randrange(1,7) for j in range(h)]
            elif mode==2:
                b=[rng.randrange(1,20) for j in range(width)]
            else:
                b=[100]+[rng.randrange(-8,9) for j in range(h)]
            vectors=[(1,)+v for v in product(range(B),repeat=h)]
            rng.shuffle(vectors); seen=set(); vv=[]
            limit=rng.randrange(2, min(len(vectors),20)+1)
            for v in vectors:
                d=dot(b,v)
                if d>0 and d not in seen:
                    seen.add(d); vv.append(v)
                    if len(vv)==limit: break
            k=rng.randrange(2,19)
            starts=[rng.choice((0,1,-1,10**25,-10**25))-rng.randrange(k)*dot(b,v) for v in vv]
            audit_family(b,B,vv,starts,k,rng,c)
    # Deficient two-position family; many distinct directions realized by a small support.
    b=[1,1,4]; B=4; A=list(range(5))+list(range(9,14))
    edges={y-x:x for x,y in combinations(A,2)}
    vv=[(1,i,j) for j in range(B) for i in range(B) if 1+i+4*j in edges]
    audit_family(b,B,vv,[edges[dot(b,v)] for v in vv],2,rng,c)
    assert c['deficient_families']>0 and c['nonhorizontal_cycle_families']>0
    # Independent unequal-box fibres for arbitrary subspaces, including those not horizontal.
    for h in range(1,5):
        for p in PRIMES:
            for _ in range(12):
                sides=[rng.randrange(1,7) for j in range(h)]
                W=[[rng.randrange(p) for j in range(h+1)] for i in range(rng.randrange(h+1))]
                rr,piv=rref(W,h+1,p); t=len(piv)
                classes=Counter()
                for v in product(*(range(B) for B in sides)):
                    q=normal(project((1,)+v,rr,piv,p),p)
                    if q is not None: classes[q]+=1
                    c['unequal_box_vectors']+=1
                assert max(classes.values(),default=0)<=mu_bound(sides,t,p)
                c['unequal_box_cases']+=1; c['unequal_box_classes']+=len(classes)
    c['rank_histogram']=dict(sorted(c['rank_histogram'].items()))
    c['failures']=0
    return dict(c)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,separators=(',',':')))
