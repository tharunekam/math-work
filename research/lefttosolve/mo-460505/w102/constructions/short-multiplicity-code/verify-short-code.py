from collections import Counter
from itertools import combinations
from math import comb, factorial, prod
import json


def norm(v):
    first = next((x for x in v if x), 0)
    return tuple(x * first % 3 for x in v)


def rank(rows):
    basis = {}
    for v in rows:
        r = list(v)
        for j in range(len(r)):
            if not r[j]:
                continue
            if j not in basis:
                basis[j] = norm(r)
                break
            a = r[j]
            r = [(x - a * y) % 3 for x, y in zip(r, basis[j])]
    return len(basis)


def signed_binomial(n, k):
    return prod(n - t for t in range(k)) // factorial(k)


def krawtchouk(i, j):
    return sum((-1)**a * 2**(j-a) * comb(i, a) * comb(108-i, j-a)
               for a in range(j+1))


def check(weights):
    L = sum(weights)
    Q, R, T = (sum(x**j for x in weights) for j in [2, 3, 4])
    E = sum(prod(weights[i] for i in I) for I in quads)
    A = []
    word_weights = Counter({0: 1})
    for h in points:
        W = sum(w for s, w in zip(cap, weights) if sum(x*y for x,y in zip(h,s))%3 == 0)
        assert (W-24)%3 == 0
        A.append((W-24)//3)
        word_weights[L-W] += 2
    M = [sum(signed_binomial(a,j) for a in A) for j in range(5)]
    assert M[:2] == [1093,4360]
    assert 2*M[2] == 12744+27*Q
    assert 2*M[3] == 5472+81*Q+R
    assert 24*M[4] == -219456+945*Q+2*Q**2+30*R-T+8*E
    assert (E-2*Q+Q**2)%3 == 0
    D = [sum(n*krawtchouk(i,j) for i,n in word_weights.items()) for j in range(5)]
    assert all(x%2187 == 0 for x in D)
    B = [x//2187 for x in D]
    assert B[:3] == [1,0,Q-108] and 3*B[3] == R-3*Q+216
    assert B[4] == 6*sum(comb(w,4) for w in weights) + 4*sum(comb(u,2)*comb(v,2) for u,v in combinations(weights,2)) + 2*E
    return dict(weights=weights,Q=Q,R=R,T=T,E=E,binomial_moments=M,macwilliams=B)


points = []
for i in range(1,3**7):
    v = tuple(i//3**j%3 for j in range(7))
    if norm(v) == v:
        points.append(v)
assert len(points) == 1093
cap = [tuple(int(i == j) for i in range(7)) for j in range(7)]
cap.append((1,1,1,0,0,0,0))
for p in points:
    if p not in cap and all(rank([a,b,p]) == 3 for a,b in combinations(cap,2)):
        cap.append(p)
        if len(cap) == 12:
            break
assert all(rank(T) == 3 for T in combinations(cap,3))
quads = [I for I in combinations(range(len(cap)),4) if rank([cap[i] for i in I]) == 3]
possibilities = []
for a in range(110):
    for t in range(113):
        delta = t-37+6*a
        lo = max(0,-delta)
        hi = min((109-a-delta)//2,comb(t,2)-6*a-delta)
        if lo <= hi:
            h0=lo
            h2=h0+delta
            h1=109-a-h0-h2
            assert h0 >= 0 and h1 >= 0 and h2 >= 0 and comb(t,2) >= 6*a+h2
            possibilities.append((a,t))
assert max(a for a,t in possibilities) == 17
assert [t for a,t in possibilities if a == 17] == list(range(20,28))
out = dict(test="synthetic weighted caps and exhaustive integer section bounds",
           projective_points=len(points),cap=cap,coplanar_four_subsets=len(quads),
           maximum_section_hosts=17,at_maximum_short_counts=[t for a,t in possibilities if a==17],
           numerical_cases=[check(w) for w in [[12,6,9]*4,[9]*12,[0,12,6,3,9,18,15,3,6,12,9,15]]])
print(json.dumps(out,indent=2))
