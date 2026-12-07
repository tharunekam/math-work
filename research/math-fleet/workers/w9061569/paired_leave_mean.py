#!/usr/bin/env python3
"""Mean-degree resonance and integer corrections for paired leave edges.

Let A be adjacency of a simple C4-free graph on N vertices, with degrees g,
mean mu, and V=sum_v(g_v-mu)^2. Its leave E joins distinct pairs with no
common neighbor; l denotes its degree vector. Write K=max_v(g_v-1+l_v).
As established in paired_leave_bound.py, suppose p>=2 isolated edges of
the leave have odd original degrees at both ends; all 2p original degrees
then equal one odd integer D. The full graph may have any other degrees.

1. Pointwise mean constraint:
    2p [N-2-D(mu-1)]² <= K V.                                  (A)
For any zero-sum real x, the C4-free identity A²=J+diag(g-1)-E gives
||Ax||² <= sum_v(g_v-1+l_v)x_v² <= K ||x||² by -2ab<=a²+b² on each
leave edge. This is W18's weighted spectral estimate, from math-work
commit a0088ed29d4370d0b2885feef83fa4ae3257f398 in
research/math-fleet/workers/w18/runs/20261204-erdos552/notes/WEIGHTED_DEGREE_ROUNDING.md.
On a counted endpoint i the number of two-step destinations other than i
is N-2, so sum_{j~i}g_j=N-2+D. Hence (A(g-mu*1))_i=N-2-D(mu-1).
Sum the squares over these 2p endpoints to obtain (A). It uses no
assumption of regularity or variance lower bound.

For any fixed real a, consider a sequence of positive integers d tending to infinity,
minimum degree at least d, N=d²+a*d+O(1) and p>=2. The zero-or-one codegree
bound gives g_i(d-1)<=N-1, so g_i=d+O_a(1), V=O_a(d²), and
K<=N-2-d(d-2)=O_a(d). The latter follows from
l_i=N-1-sum_{j~i}(g_j-1). Write b=mu-d and j=D-d. Then
N-2-D(mu-1)=d(a+1-j-b)+O_a(1) (with constants also depending on the
fixed bound implicit in the order error). Thus
    |b-(a+1-j)| <= O_a(sqrt(d/p)+1/d).
If the distance from b to a+1 minus the integers stays at least a fixed
epsilon>0, then p=O_{a,epsilon}(d), an improvement on the general
O_a(d^(3/2)) bound. This includes every fixed real Ramsey offset c via
a=2c+1. It does not impose that distance on a candidate graph.

2. Exterior incidence refinements. Put m=N-2p and T=2p(D-1). For an outside
vertex v let h_v count pairs whose exterior neighborhoods contain v. Each
pair contributes 2(D-1) outside points, with intersections exactly four,
so sum h=T and sum h²=2p(D-1)+4p(p-1). Put
    L=N(D-3)+2p(N-D²+D+2)-4p².
Expanding gives m sum h²-T²=2p L. For r=T modulo m,
    2p L >= r(m-r).                                             (B)
The minimum sum of m integer squares at fixed sum occurs with entries
floor(T/m) or ceil(T/m), by moving one unit from a larger to a smaller
entry whenever they differ by at least two. Multiplication by m and
subtraction of T² gives the bound. In particular N=105,D=9,p=24 survives
L>=0, but gives 288>=630 in (B), excluding this triple.

For completeness there are infinitely many integer tuples passing L=0
and failing (B). Take any even u>=4, D=u²+1,
2p=(u-1)(u²-2), N=(u-1)(u³+u²-2). Then m=(u-1)u³ and the incidence mean
T/m=(u²-2)/u=u-2/u is not an integer. Substitution gives L=0.
These are candidate parameter tuples, without a claim of graph existence
or an O(1)-error relation to a fixed Ramsey offset.

Let mu_e and V_e denote the outside mean degree and sum of squared degree
deviations from that outside mean, using original degrees. Endpoint row
counts also show sum_out h_v*g_v=2p(N-2): remove each endpoint's partner,
of degree D, from its neighborhood, then sum over all endpoints. Every
outside vertex hits at most one vertex per pair. Cauchy on the two centered
outside vectors proves the exact covariance form
    2p*m [N-2-(D-1)mu_e]² <= L V_e.                            (C)
In particular exact equality in the original real incidence bound (L=0)
forces this exterior mean exactly, as well as integral incidence mean.
These inequalities restrict candidates with many paired leave edges.
A general graph may have no such edges, so the Erdős 552(ii) root is open.

The finite audit uses the pinned graph included with paired_leave_bound.py,
from https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_n22e52.s6 .
"""

from fractions import Fraction
from itertools import combinations
import json


def record_rows():
    data=':U__@_bbC`CaD`EdFG_BgHIeFIaCJeKaLM_HMbGNcLOfKPQdMN`QRS'
    n=ord(data[1])-63
    rows=[0]*n
    v=0
    for char in data[2:]:
        code=ord(char)-63
        v+=code>>5
        x=code&31
        if max(x,v)>=n:
            break
        if x>v:
            v=x
        else:
            assert x<v
            rows[x]|=1<<v
            rows[v]|=1<<x
    return rows


def main():
    rows=record_rows()
    n=len(rows)
    g=[a.bit_count() for a in rows]
    mu=Fraction(sum(g),n)
    variance=sum((d-mu)**2 for d in g)
    leave=[0]*n
    for i,j in combinations(range(n),2):
        c=(rows[i]&rows[j]).bit_count()
        assert c<=1
        if not c:
            leave[i]|=1<<j
            leave[j]|=1<<i
    pairs=[(i,j) for i,j in combinations(range(n),2)
           if g[i]%2 and g[j]%2 and leave[i]==1<<j and leave[j]==1<<i]
    assert pairs==[(2,7),(4,6)]
    p=len(pairs)
    d=g[pairs[0][0]]
    assert all(g[i]==g[j]==d for i,j in pairs)
    k=max(x-1+l.bit_count() for x,l in zip(g,leave))
    assert 2*p*(n-2-d*(mu-1))**2<=k*variance
    endpoints={i for pair in pairs for i in pair}
    outside=[i for i in range(n) if i not in endpoints]
    degree=[g[i] for i in outside]
    h=[sum(bool(rows[i]&((1<<x)|(1<<y))) for x,y in pairs) for i in outside]
    m=len(h)
    total=2*p*(d-1)
    remainder=total%m
    slack=n*(d-3)+2*p*(n-d*d+d+2)-4*p*p
    assert sum(h)==total and m*sum(x*x for x in h)-total*total==2*p*slack
    assert 2*p*slack>=remainder*(m-remainder)
    outside_mean=Fraction(sum(degree),m)
    outside_variance=sum((x-outside_mean)**2 for x in degree)
    assert sum(x*y for x,y in zip(h,degree))==2*p*(n-2)
    assert 2*p*m*(n-2-(d-1)*outside_mean)**2<=slack*outside_variance
    for u in range(4,102,2):
        D=u*u+1
        twice_p=(u-1)*(u*u-2)
        N=(u-1)*(u**3+u*u-2)
        M=N-twice_p
        T=twice_p*(D-1)
        assert N*(D-3)+twice_p*(N-D*D+D+2)-twice_p**2==0
        assert T%M!=0
    assert 2*24*(105*(9-3)+48*(105-81+9+2)-4*24**2)==288
    assert (384%57)*(57-384%57)==630
    print(json.dumps({'N':n,'D':d,'p':p,'actual_mean':str(mu),'outside_mean':str(outside_mean),
                      'integer_obstruction_examples':49,'finite_strict_slacks':[288,630]}))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization')
    main()
