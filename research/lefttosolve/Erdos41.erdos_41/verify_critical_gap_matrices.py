"""Exact rational replay for universal colored B_h gap matrices."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from random import Random
import json


def rref(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    if not a:
        return [], []
    m, n = len(a), len(a[0])
    p = []
    for j in range(n):
        i = len(p)
        pivot = next((k for k in range(i, m) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        scale = a[i][j]
        a[i] = [x / scale for x in a[i]]
        for k in range(m):
            if k != i and a[k][j]:
                scale = a[k][j]
                a[k] = [x-scale*y for x, y in zip(a[k], a[i])]
        p.append(j)
    return a[:len(p)], p


def null_basis(matrix, n):
    rows, piv = rref(matrix)
    result = []
    for j in range(n):
        if j in piv:
            continue
        v = [Fraction(0)] * n
        v[j] = 1
        for row, k in zip(rows, piv):
            v[k] = -row[j]
        den = lcm(*(x.denominator for x in v))
        result.append(tuple(int(x*den) for x in v))
    return result


@lru_cache(None)
def short(n, h):
    out = [((), h)]
    for _ in range(n):
        out = [(a+(k,), left-abs(k)) for a, left in out for k in range(-left,left+1)]
    return tuple(a for a,l in out if any(a) and next(z for z in a if z) > 0)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def classify(matrix, h, rev=False):
    n = len(matrix[0])
    r = list(range(n))
    steps = []
    while r:
        restricted = [[row[j] for j in r] for row in matrix]
        basis = null_basis(restricted, len(r))
        cs = short(len(r), h)
        v = next((v for v in (reversed(cs) if rev else cs)
                  if all(dot(v,k) == 0 for k in basis)), None)
        if not v:
            return steps, r, basis
        support = [j for j, a in zip(r,v) if a]
        old_rank = len(r)-len(basis)
        r = [j for j,a in zip(r,v) if not a]
        after_rank = len(r)-len(null_basis([[row[j] for j in r] for row in matrix],len(r)))
        steps.append((support,[a for a in v if a],old_rank-after_rank))
    return steps,r,[]


def avoid(basis, n, h):
    if n == 0:
        return []
    # Each tested short form is a nonzero polynomial.
    cs=short(n,h)
    for t in range(1, (len(basis)-1)*len(cs)+2):
        u = [sum(t**k*b[j] for k,b in enumerate(basis)) for j in range(n)]
        if all(dot(c,u)!=0 for c in cs):
            return u
    raise AssertionError("union of hyperplanes exhausted")


def ordinary(row,h):
    seen=set()
    for xs in combinations_with_replacement(row, h):
        s=sum(xs)
        if s in seen:
            return False
        seen.add(s)
    return True


def certify(matrix,h):
    steps,r,basis=classify(matrix,h)
    _,r2,_=classify(matrix,h,True)
    assert r==r2
    rank=len(rref(matrix)[1])
    n=len(matrix[0])
    if not r:
        assert n<=h*rank
        if n==h*rank:
            assert len(steps)==rank
            assert all(len(js)==h and all(abs(a)==1 for a in coeffs) and drop==1
                       for js,coeffs,drop in steps)
    u=[0]*n
    for j,v in zip(r,avoid(basis,len(r),h)):
        u[j]=v
    assert all(dot(row,u)==0 for row in matrix)
    old=[0,1]
    K=1+h*(max(old)+1)
    L=2*h*max(map(abs,u))+3
    sites=old[:]
    for j,v in enumerate(u):
        base=L*(h+1)**(j+1)
        sites.append(K*base)
        if v:
            sites.append(K*(base+v))
    assert len(set(sites))==len(sites) and ordinary(sites,h)
    return len(steps),len(r)


def main():
    results={}
    cases=[("all_2_by_3_ternary_h2",2,3,product((-1,0,1),repeat=6)),
           ("all_2_by_4_binary_h2",2,4,product((0,1),repeat=8)),
           ("all_1_by_3_bounded_h3",3,3,product(range(-4,5),repeat=3))]
    for name,h,e,rows in cases:
        cnt=full=partial=free=0
        for raw in rows:
            mat=[raw[j:j+e] for j in range(0,len(raw),e)]
            k,n=certify(mat,h)
            cnt += 1
            full += (n==0)
            free += (k==0)
            partial += (k>0 and n>0)
        results[name]=dict(tested=cnt,full=full,partial=partial,free=free)
    rng=Random(4114)
    examples=[[[1,1,1,0,0,0],[3,-2,4,1,-1,1]],
              [[1,1,1,1,0,0],[0,0,1,1,1,1]],
              [[1,1,1,0,0,0],[0,0,0,4,1,1]]]
    for _ in range(100):
        examples.append([[rng.randint(-4,4) for _ in range(6)] for _ in range(2)])
    results["critical_2_by_6_h3"]={"tested":len(examples),"first_three":
        [dict(steps=x,open_roles=y) for x,y in (certify(a,3) for a in examples[:3])]}
    for a in examples[3:]:
        certify(a,3)
    middle=[[1,1,1,1,0,0],[0,0,1,1,1,1]]
    steps,r,basis=classify(middle,3)
    results["explicit_nontriangular_kernel"]={"matrix":middle,"gap_vector":avoid(basis,len(r),3)}
    return results


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
