#!/usr/bin/env python3
"""A parity-conditioned projective-plane completion for C4-free graphs.

Theorem. Let q be any even integer >=2 and N=q²+q+1. Let G be a simple
C4-free graph with a set C of q+1 vertices of degree q, and all q² other
vertices O of degree q+1. The leave E joins distinct pairs without a common
G-neighbor. Suppose deg_E(v) and deg_G(v) have the same parity for every v.
Adding a diagonal 1 to the adjacency matrix at every vertex of C gives the
incidence matrix of a projective plane of order q carrying a polarity.

Proof. Write A for adjacency, g for its vector of degrees, t_v for the
number of original neighbors of v in C, and l_v for its leave degree.
Uniqueness of common neighbors of distinct vertices gives over the integers
    M=A²=J+diag(g-1)-E,       l_v=N-1-sum_{u~v}(g_u-1)=q*1_C(v)+t_v.
Over F₂, M1=0 since N is odd and l≡g. Because g=A1 and A commutes with M,
Mg=0. Also Jg=0 by handshaking and g_v(g_v-1)=0 mod 2. Thus Eg=0: every
vertex has an even number of ordinary leave neighbors.

Set z_v=t_v-1_O(v). Every z_v is a nonnegative even integer: on C the
number t is even; on O it is odd and >=1. Sum_v z_v=q since sum t=q(q+1).
Let s count G-edges inside C, and e_C,e_O count leave edges inside C,O.
The excess of total leave degree on C over total leave degree on O is 4s,
so e_C-e_O=2s. Counting covered pairs in C by their unique common neighbor,
    2e_C=q(q+1)-sum_v t_v(t_v-1).
Here sum_C z=2s, and sum t(t-1)=sum z²+q-4s. Therefore
    e_O=(q²-sum z²)/2=sum_{u<v} z_u*z_v.
If z_v=0 on O then l_v=1, and its unique leave neighbor lies in C by Eg=0.
Writing h for the number of positive z, this gives e_O<=h(h-1)/2, while
the products give e_O>=4*h(h-1)/2. Hence h=1. The unique positive z cannot
lie in C, for an edge of G[C] makes both endpoints positive. Consequently C
is independent, a unique ordinary pole p is adjacent to all C, and every
other ordinary has exactly one original neighbor in C. The pole has no
original ordinary neighbor. Also e_O=e_C=0; each private ordinary (O minus
the pole) has one leave neighbor in C and the pole has all of C in its leave.

Partition private vertices by the unique original center they neighbor.
Each of the q+1 groups has q-1 members. Let H be adjacency on the private
vertices and K the block-diagonal matrix with all-ones blocks for groups.
Each private vertex has degree q in H. Two different vertices in one group
have a common center, so have zero private common neighbors. Two vertices
in different groups share neither a center nor the pole; they are outside
the leave and have exactly one private common neighbor. It follows that
    H²=qI+J-K.
Since H commutes with J and H², it commutes with K. For i in group a and j
in group b, (HK)_ij counts i's neighbors in b, and (KH)_ij counts j's
neighbors in a. The counts are consequently constant between two fixed
groups. They are at most one, since two neighbors in a group would have
a second common neighbor besides their center. In particular each group
has uniform internal degree 0 or 1. Its size q-1 is odd, ruling out degree
1 by handshaking. Each private vertex therefore has one neighbor in every
other group and none in its own. Its sole leave neighbor is its own center:
it has a common private neighbor with every other center. Together with the
pole and the independent C, this proves E=A I_C+I_C A, for diagonal I_C
indicating C. Using M=J+qI-I_C-E we get B²=qI+J for B=A+I_C.

The symmetric binary B has row and column sums q+1. Its distinct rows
meet once and its distinct columns meet once. They define points and lines
with both uniqueness axioms. For nondegeneracy, choose two points on a
line and a third off it; the three joining lines use 3q points, strictly
less than q²+q+1 for q>=2. A fourth off them gives a quadrangle. Symmetry
interchanging row and same-labelled column defines the polarity.

Arithmetic. For every integer m>=0, q=36m+6 has q≡2 (mod 4) and 3||q.
Bruck-Ryser requires such a plane order to be a sum of two integer squares;
if 3 divides such a sum, it divides both coordinates, giving 9|q. Thus
there is no G with the stated degree sequence and leave parity for this
infinite family. Other degree sequences or parity patterns may witness the
minimum degree required for Erdős 552(ii). Its unbounded saving remains open.

Provenance. W18 on math-work (a0088ed29d4370d0b2885feef83fa4ae3257f398)
already established the arbitrary-graph leave matrix and local row counts.
The argument above gives a short sufficient parity condition and explicit
completion, without an assumption of a geometric host. The stated degree
sequence has q(q+1)²/2 edges. Füredi's classical extremal rigidity theorem
for q>13 already yields a polarity graph at equality, without the parity
hypothesis. He, Ma and Yang extend polarity stability to near-extremal
graphs for large even q. In particular the degree-sequence exclusion for q>=42 on the
displayed progression also follows from Füredi and Bruck-Ryser. No new
unconditional extremal threshold or unrestricted Ramsey bound is asserted.

Z. Füredi, On the Number of Edges of Quadrilateral-Free Graphs (1996),
https://doi.org/10.1006/jctb.1996.0052 .
Z. Füredi and M. Simonovits, The history of degenerate (bipartite) extremal
graph problems, Theorem 3.8, https://www.renyi.hu/~miki/FurediSimW.pdf .
J. He, J. Ma and T. Yang, Some extremal results on 4-cycles (2021),
https://www.sciencedirect.com/science/article/pii/S0095895621000071 .
R. H. Bruck and H. J. Ryser, The Nonexistence of Certain Finite Projective
Planes (1949), https://doi.org/10.4153/CJM-1949-009-2 .

Independent finite replay. The script audits every labelled q=2 graph with
the fixed degree classes, and orthogonal polarity graphs over F_2,F_4,F_8,
F_16. Those graphs use homogeneous triples up to scalar and the standard
dot product. Distinct polar lines meet in one point. In characteristic two
the absolute points form the line x+y+z=0 and its pole is [1:1:1].
"""

from collections import Counter
from itertools import combinations
import json


def verify(rows, q):
    n = len(rows)
    full = (1 << n) - 1
    degrees = [r.bit_count() for r in rows]
    low = sum(1 << i for i, degree in enumerate(degrees) if degree == q)
    ordinary = full ^ low
    assert n == q*q + q + 1 and low.bit_count() == q + 1
    assert all(d in (q, q+1) for d in degrees)
    assert all(not (r >> i & 1) for i, r in enumerate(rows))
    assert all(((rows[i] >> j) ^ (rows[j] >> i)) & 1 == 0 for i,j in combinations(range(n), 2))
    leave = [0]*n
    for i,j in combinations(range(n), 2):
        count = (rows[i] & rows[j]).bit_count()
        if count > 1:
            return 'has_four_cycle'
        if count == 0:
            leave[i] |= 1 << j
            leave[j] |= 1 << i
    t = [(r & low).bit_count() for r in rows]
    ell = [r.bit_count() for r in leave]
    assert all(ell[i] == t[i] + q * (low >> i & 1) for i in range(n))
    if any((l-d) % 2 for l,d in zip(ell,degrees)):
        return 'fails_parity'
    assert all((r & ordinary).bit_count() % 2 == 0 for r in leave)
    z = [t[i] - (ordinary >> i & 1) for i in range(n)]
    assert min(z) >= 0 and all(v % 2 == 0 for v in z) and sum(z) == q
    e_oo = sum((r & ordinary).bit_count() for i,r in enumerate(leave) if ordinary >> i & 1)//2
    assert 2 * e_oo == q*q - sum(v*v for v in z)
    pole, = (i for i,v in enumerate(z) if v)
    assert (ordinary >> pole) & 1 and z[pole] == q
    assert rows[pole] == low == leave[pole]
    assert all(leave[i] == (rows[i] if low >> i & 1 else rows[i] & low) for i in range(n))
    completed = [r | ((low >> i & 1) << i) for i,r in enumerate(rows)]
    assert all(r.bit_count() == q+1 for r in completed)
    assert all((completed[i] & completed[j]).bit_count() == 1 for i,j in combinations(range(n),2))
    return 'completed'


def degree_graphs(degrees):
    n = len(degrees)
    rows = [0]*n
    def extend(i):
        if i == n:
            yield tuple(rows)
            return
        need = degrees[i] - rows[i].bit_count()
        available = [j for j in range(i+1,n) if rows[j].bit_count()<degrees[j]]
        if not 0 <= need <= len(available):
            return
        for chosen in combinations(available, need):
            for j in chosen:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
            yield from extend(i+1)
            for j in chosen:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
    yield from extend(0)


def polarity_graph(q):
    modulus = {2: 3, 4: 7, 8: 11, 16: 19}[q]
    def field_product(a,b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return result
    products = [[field_product(a,b) for b in range(q)] for a in range(q)]
    points = [(1,x,y) for x in range(q) for y in range(q)] + [(0,1,x) for x in range(q)] + [(0,0,1)]
    rows = [0]*len(points)
    for i,j in combinations(range(len(points)),2):
        x,y = points[i],points[j]
        if products[x[0]][y[0]] ^ products[x[1]][y[1]] ^ products[x[2]][y[2]] == 0:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization')
    counts = Counter()
    for rows in degree_graphs([2]*3 + [3]*4):
        verdict = verify(rows, 2)
        counts[verdict] += 1
        if verdict == 'fails_parity':
            with_loops = [r | ((1 << i) if i < 3 else 0) for i,r in enumerate(rows)]
            assert any((with_loops[i] & with_loops[j]).bit_count() != 1
                       for i,j in combinations(range(7),2))
    assert counts == {'has_four_cycle':457, 'completed':24, 'fails_parity':72}
    checks = {q: verify(polarity_graph(q),q) for q in (2,4,8,16)}
    assert counts['completed'] and all(v=='completed' for v in checks.values())
    print(json.dumps({'labeled_q2_degree_graphs': dict(counts), 'prime_power_examples': checks}, indent=2))
