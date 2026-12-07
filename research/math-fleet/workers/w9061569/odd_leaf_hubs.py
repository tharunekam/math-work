#!/usr/bin/env python3
"""Odd vertices of leave degree one in arbitrary C4-free graphs.

Let G be a simple C4-free graph, with adjacency A, degrees g and maximum
degree Delta. Its leave E joins distinct pairs with no common neighbor.
Write U for ALL vertices with odd g and leave degree one, s=|U|, h(u) for
their unique leave neighbor, H=h(U), k=|H|, and b_j=|h^{-1}(j)|. No lower
bound on the number p of reciprocal pairs h(u)=v,h(v)=u is assumed.

Structure. The graph on any original neighborhood is a matching together
with isolates. For u in U, at least one of its odd number of neighbors
is unmatched and therefore has zero codegree with u. Thus u is adjacent
in G to h(u). Since A²=J+diag(g-1)-E, its commutator with A gives
    A_{u,h(v)}-A_{h(u),v}=(g_u-g_v)(1-A_uv),   u,v in U.
The right side is even; thus both sides vanish. If h(u) and h(v) differ,
then A_{u,h(v)}=A_{h(u),v}=0. Indeed a reciprocal pair gives diagonal
zeros, and otherwise u,v,h(u),h(v) are four distinct vertices: if a hub
is the other leaf, reciprocity follows from its leave degree one. Two
nonzero cross entries would complete a four-cycle with the known hub
edges. Consequently each u has exactly one original neighbor in H.

Any two U vertices of distinct original degree must be adjacent. If s>=4
and a degree class has size >=2, there is at most one vertex outside it:
two from each side would give K2,2. If there is no such class, four U
vertices give a clique, also impossible. Thus at most one exception to
a common degree exists when s>=4. A sole exception has s-1 neighbors,
so s>Delta+1 forces complete homogeneity if s>=4. For s<=3 this
large-group argument is not used; the adjacency rule still holds.
For s=1 the degree is trivially common. Two unequal degrees can occur
for s=2; for s=3 the size patterns not excluded by this rule alone
are (3),(2,1),(1,1,1). If any fiber has size>=2, its leaves are
independent (a triangle through their hub would contradict its uncovered
incident edges) and have equal degree. Any U vertex of different degree
would share both leaves as original neighbors with the hub. This would
form a four-cycle, since a repeated-fiber hub itself has leave degree>=2
and lies outside U. Hence a repeated fiber forces homogeneity for any s.

Incidence count. For an outside vertex w in V minus H, let h_w count its
original neighbors in U, and put T=sum_{u in U}(g_u-1). Then sum h=T.
Every unordered pair of leaves in a single fiber has its unique common
neighbor at the hub. Distinct fibers have one common neighbor outside H,
except for reciprocal pairs, which have none. Consequently
    sum h(h-1)=s(s-1)-sum_j b_j(b_j-1)-2p,
    T² <= (N-k)[T+s(s-1)-sum_j b_j(b_j-1)-2p].                    (1)
Here N is the order. This remains valid if V minus H includes members
of U: the incidence count is on the indicated columns of the simple A.

For minimum degree >=d>=2 and s>0, dropping the nonpositive terms gives
    k <= N - s(d-1)²/(d+s-2)
      = N-(d-1)² + (d-1)²(d-2)/(d+s-2),                          (2)
since x²/(x+s(s-1)) increases with x>=s(d-1)>0. At fixed c>=0 and
N=d²+(2c+1)d+O(1), d tending to infinity through integers, (2) gives
k=O_c(d+d³/s). In particular a positive-density U has O_c(d) hubs.
If the hub map is injective, k=s and limsup s/d^(3/2)<=1: multiply
the last term of (2) by s, use s/(d+s-2)<=1, and solve the quadratic.
These statements include p=0.

Degree resonance. Set mu=average g, V=sum(g-mu)^2 and K=max(g-1+deg_E).
If U has common degree D then its row count gives the exact inequality
    s [N-2-D(mu-1)]² <= K V.                                      (3)
For each u the coordinate of A(g-mu*1) is N-2-D(mu-1). The zero-sum
estimate ||Ax||²<=K||x||² follows by expanding the leave identity and
using -2ab<=a²+b² on each leave edge. W18 previously established that
estimate and the commutator (math-work a0088ed29d4370d0b2885feef83fa4ae3257f398).
The earlier paired_leave_mean.py applied it to reciprocal pairs. If an
exceptional U degree exists, summing over the majority replaces s by s-1.

Density at Ramsey orders. For the fixed-c orders in (2) write X=2c+2.
If s/N converges to rho>0 then s>=4 and s>Delta+1 for large d, since
Delta(d-1)<=N-1 by local two-step counting. All U have degree D=d+j,
where 0<=j<=X+o(1). Pass to a subsequence with the integer j constant.
We also have K=O_c(d) by deg_E(v)<=N-1-d(d-1), and V=O_c(d²).
Equation (3) then yields mu-d -> X-j. The mean comes from a fraction
rho of degree surplus j and the rest in [0,X+o(1)]. Therefore
    rho*j <= X-j,                 rho*(X-j) <= j.                 (4)
In particular if c=m-1/2, integer m>=1, then X=2m+1 and (4) gives
limsup s/N<=m/(m+1): split into j<=m and j>=m+1. If c is a nonnegative
integer and d+c is odd, j=c+1 is excluded by oddness of D, and the
same split gives limsup s/N<=c/(c+2).

If s/N->1 then necessarily X=2j, so c is an integer, j=c+1 eventually,
and d+c is even. In this case k/d->1. Indeed s<=k*Delta (hub neighbors
are distinct), while (2) gives k=O_c(d). Along a subsequence k/d->lambda
we have lambda>=1. With homogeneous D, (1) and sum b_j²>=s²/k give
    (D-1)² <= (N-k)[1+(D-1)/s-1/k].
Subtract d², divide by d, and pass to the limit. The inequality becomes
2(j-1) <= 2c+1-lambda+1-1/lambda, hence lambda+1/lambda<=2.
The only positive possibility is 1.

Sharp examples. In the standard orthogonal polarity graph over a field
of even order q the q+1 absolute points form a line. Its pole neighbors
all of them, and every other nonabsolute point has a unique absolute
neighbor. The leave consists of these original edges incident to an
absolute point: distinct polar lines meet once, and that intersection
is removed as a loop only for an adjacent absolute endpoint. Thus q²-1
ordinary private leaves have odd degree q+1, p=0, and there are q+1 hubs.
Taking d=q-c for each fixed nonnegative integer c attains density one
and k/d->1 at the stated orders. For a finite-field construction and
sources see parity_plane_completion.py. W18's ODD_SLACK_SHARPNESS.md also
gives complementary average leave-degree bounds at several integer slopes.
The estimates here permit graphs where U is sparse or empty. They do
not imply the full Erdős 552(ii) statement for arbitrary c.

Finite audit. The four sparse6 witnesses below are from Brendan McKay's
extremal graph data. They include actual unequal private degrees, zero
reciprocal pairs with distinct or repeated hubs, and two reciprocal pairs.
https://users.cecs.anu.edu.au/~bdm/data/extremal.html
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json


def decode(record):
    n=ord(record[1])-63
    width=(n-1).bit_length()
    bits=''.join(format(ord(c)-63,'06b') for c in record[2:])
    rows=[0]*n
    v=0
    for off in range(0,len(bits)-width,width+1):
        v+=int(bits[off])
        x=int(bits[off+1:off+width+1],2)
        if max(x,v)>=n:
            break
        if x>v:
            v=x
        else:
            assert x<v and not(rows[x]>>v&1)
            rows[x]|=1<<v
            rows[v]|=1<<x
    return rows


def check(rows):
    n=len(rows)
    g=[r.bit_count() for r in rows]
    e=[0]*n
    for i,j in combinations(range(n),2):
        cnt=(rows[i]&rows[j]).bit_count()
        assert cnt<=1
        if cnt==0:
            e[i]|=1<<j
            e[j]|=1<<i
    leaves=[i for i,r in enumerate(e) if g[i]%2 and r.bit_count()==1]
    hub={i:e[i].bit_length()-1 for i in leaves}
    fibers=Counter(hub.values())
    hubs=set(fibers)
    assert all({j for j in hubs if rows[i]>>j&1}=={hub[i]} for i in leaves)
    for i,j in combinations(leaves,2):
        assert g[i]==g[j] or rows[i]>>j&1
    s,k=len(leaves),len(hubs)
    deg_count=Counter(g[i] for i in leaves)
    if s>=4:
        assert max(deg_count.values())>=s-1
        if s>max(g)+1:
            assert len(deg_count)==1
    if any(b>=2 for b in fibers.values()):
        assert len(deg_count)==1
    p=sum(hub[i] in hub for i in leaves)//2
    mult=[sum(rows[v]>>i&1 for i in leaves) for v in range(n) if v not in hubs]
    total=sum(g[i]-1 for i in leaves)
    assert sum(mult)==total
    assert sum(x*(x-1) for x in mult)==s*(s-1)-sum(b*(b-1) for b in fibers.values())-2*p
    assert total**2<=(n-k)*sum(x*x for x in mult)
    if s and min(g)>=2:
        d=min(g)
        assert (n-k)*(d+s-2)>=s*(d-1)**2
    mu=Fraction(sum(g),n)
    rhs=max(d-1+r.bit_count() for d,r in zip(g,e))*sum((d-mu)**2 for d in g)
    assert sum((n-2-g[i]*(mu-1))**2 for i in leaves)<=rhs
    return [n,s,k,p,sorted(deg_count)]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization')
    data=[
        (':CcK',[4,2,2,1,[1,3]]),
        (':H`?KHrHCcaSL',[9,3,3,0,[3,5]]),
        (':T__@_bbC`CaD`EdFG_BgHIcEaFKiJKLeFIaCJ_HKbGLnOPQ`DMR',[21,15,5,0,[5]]),
        (':U__@_bbC`CaD`EdFG_BgHIeFIaCJeKaLM_HMbGNcLOfKPQdMN`QRS',None),
    ]
    result=[check(decode(record)) for record,expected in data]
    for actual,(_,expected) in zip(result,data):
        assert expected is None or actual==expected
    assert result[-1][3]==2
    print(json.dumps({'records_n_s_k_p_degrees':result}))
