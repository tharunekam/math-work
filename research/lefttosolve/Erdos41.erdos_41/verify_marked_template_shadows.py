#!/usr/bin/env python3
"""Exact finite regressions of the ordered marked-template shadow criterion.

No depth-15 optimization or Lean checking. Sympy is used for exact rational
linear algebra, and all triple sums are independently enumerated.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import factorial, lcm
from random import Random
from sympy import Matrix, zeros

SEED = (0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074)
RNG = Random(41048)
COUNTS = Counter()


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def b3(a):
    seen = set()
    for triple in combinations_with_replacement(a,3):
        s = sum(triple)
        assert s not in seen, (a,triple,s)
        seen.add(s)
    COUNTS['triple_sums'] += len(seen)


def gap_row(m, plus, minus):
    # Coefficient of gap j is the sum of vertex coefficients at i>j.
    v = [0]*m
    for i in plus: v[i] += 1
    for i in minus: v[i] -= 1
    assert sum(v) == 0
    return tuple(sum(v[j+1:]) for j in range(m-1))


def forms(m, degree=None, equal_rank=False):
    out = set()
    for k in ([degree] if degree else range(1,4)):
        for p,q in combinations(list(combinations_with_replacement(range(m),k)),2):
            if equal_rank and sum(p)!=sum(q): continue
            if set(p)&set(q): continue  # reduced forms suffice
            row=gap_row(m,p,q)
            out.add(row)
    return sorted(out)


def gaps(x):
    return tuple(b-a for a,b in zip(x,x[1:]))


def cumulative(g):
    v=[0]
    for a in g: v.append(v[-1]+a)
    return v


def matrix(rows,n):
    return Matrix(rows) if rows else zeros(0,n)


def normal_form(B,g):
    d=B*Matrix(g)
    m=B.cols
    r=B.rank()
    c=zeros(m,1)
    if not r:
        assert B*c==d
        return tuple(Matrix(g)),0
    L=max(1,max(map(abs,B)))
    H=max(map(abs,d))
    rp=list(B.T.rref()[1])
    R=B[rp,:]
    cp=list(R.rref()[1])
    S=R[:,cp]
    det=abs(int(S.det()))
    assert 0<det<=factorial(r)*L**r
    cv=S.inv()*d[rp,:]
    for i,z in zip(cp,cv): c[i]=z
    assert B*c==d
    assert sum(z!=0 for z in c)<=r
    E=factorial(r)*L**(r-1)*H
    assert max(map(abs,c))<=E
    assert all((det*z).is_Integer for z in c)
    h=Matrix(g)-c
    assert B*h==zeros(B.rows,1)
    assert max(map(abs,cumulative(c)))<=r*E
    COUNTS['normal_forms']+=1
    COUNTS['dependent_equations']+=B.rows-r
    if min(g)>E:
        assert min(h)>0
        COUNTS['positive_local_shadows']+=1
    return tuple(h),E


def generic_positive_direction(B,m):
    basis=[]
    for x in B.nullspace():
        D=lcm(*(int(z.q) for z in x))
        basis.append(tuple(int(D*z) for z in x))
    assert basis
    fs=forms(m)
    values=[tuple(dot(f,b) for b in basis) for f in fs]
    # Integer base chosen so the last nonzero coefficient dominates all lower ones.
    K=2+max(abs(z) for v in values for z in v)
    perturb=[sum(b[i]*K**j for j,b in enumerate(basis)) for i in range(m-1)]
    # All examples here are chosen to admit the all-ones positive direction.
    assert B*Matrix([1]*(m-1))==zeros(B.rows,1)
    T=1+max(max(map(abs,perturb)),max(abs(dot(f,perturb)) for f in fs))
    h=[T+z for z in perturb]
    assert min(h)>0 and B*Matrix(h)==zeros(B.rows,1)
    for f,vals in zip(fs,values):
        assert (dot(f,h)==0)==(not any(vals))
        COUNTS['generic_form_checks']+=1
    return h


def append_clone(A,x,B,h):
    v=cumulative(h)
    t=3*(max(A)-min(A))+3*(max(x)-min(x))+1
    base=[a+t*b for a,b in zip(x,v)]
    s=3*max(max(A),max(base))+1
    y=tuple(z+s for z in base)
    assert min(y)>max(A)
    assert min(gaps(y))>max(A)-min(A)
    assert B*Matrix(gaps(y))==B*Matrix(gaps(x))
    COUNTS['mark_checks']+=B.rows
    all_a=tuple(sorted((*A,*y)))
    b3(all_a)
    # Independent check that every old or new positive difference is unique.
    ds=[b-a for a,b in combinations(all_a,2)]
    assert len(ds)==len(set(ds))
    COUNTS['difference_checks']+=len(ds)
    normal_form(B,gaps(y))
    COUNTS['clones']+=1
    return all_a


def dual_packing(rows, w, C):
    # rows are ordered disjoint realizations in a single B3 set (or a test
    # family of all-distinct positive gaps for the elementary rearrangement).
    W=sum(w)
    sw=sorted((a for a in w if a>0),reverse=True)
    V=sum((2*j+1)*a for j,a in enumerate(sw))
    assert W>0 and V>0
    k=len(rows)
    distinct=[g for row in rows for g,a in zip(row,w) if a>0]
    assert len(distinct)==len(set(distinct)) and min(distinct)>0
    total=sum(dot(row,w) for row in rows)
    assert all(dot(row,w)<=C for row in rows)
    assert 2*total>=k*(k*V+W)
    assert k*V+W<=2*C
    COUNTS['dual_packing_checks']+=1


def main():
    b3(SEED)
    # Positive systems: random seed subrows and rank-balanced quartic marks.
    for j in range(40):
        m=RNG.randint(4,8)
        x=tuple(sorted(RNG.sample(SEED,m)))
        fs=forms(m,2,True)
        chosen=RNG.sample(fs,RNG.randint(1,len(fs)))
        # Include duplicate/dependent rows in some systems.
        if j%3==0: chosen += chosen[:2]
        B=matrix(chosen,m-1)
        h=generic_positive_direction(B,m)
        normal_form(B,gaps(x))
        A=SEED
        for _ in range(3): A=append_clone(A,x,B,h)
        COUNTS['positive_templates']+=1
    # General arbitrary systems and exact pivot correction, including
    # inconsistent-with-positive-shadow marks but consistent with the row.
    for j in range(160):
        m=RNG.randint(3,10)
        x=tuple(sorted(RNG.sample(SEED,m)))
        fs=forms(m,2)
        chosen=RNG.sample(fs,RNG.randint(1,min(20,len(fs))))
        if j%2==0: chosen+=chosen[:3]
        B=matrix(chosen,m-1)
        normal_form(B,gaps(x))
    # Genuine two-copy negative example.  Both have g1+g3=20.
    a=(0,3,100,117,10000,10007,20777,20790)
    b3(a)
    dual_packing([gaps(a[:4]),gaps(a[4:])],(1,0,1),20)
    # Every disjoint collection of four-point templates grouped by shift
    # in the supplied exact row.  Greedy disjoint subcollections are enough
    # to exercise the inequality; no maximal-packing claim is made.
    groups=defaultdict(list)
    for x in combinations(SEED,4): groups[dot(gaps(x),(1,0,1))].append(x)
    for d,rs in groups.items():
        used=set(); chosen=[]
        for x in rs:
            if not used.intersection(x):
                used.update(x); chosen.append(gaps(x))
        dual_packing(chosen,(1,0,1),d)
    # Independent rearrangement regression with arbitrary positive/zero weights.
    for _ in range(1200):
        m=RNG.randint(1,9); k=RNG.randint(1,12)
        w=[RNG.randint(0,20) for _ in range(m)]
        if not any(w): w[0]=1
        g=RNG.sample(range(1,10000),k*m)
        rs=[g[i*m:(i+1)*m] for i in range(k)]
        dual_packing(rs,w,max(dot(row,w) for row in rs))
    print('PASS')
    for key in sorted(COUNTS): print(f'{key}: {COUNTS[key]}')


if __name__=='__main__': main()
