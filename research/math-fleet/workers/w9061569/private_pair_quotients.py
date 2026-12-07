"""Mutually private pairs of arbitrary parity in a simple C4-free graph.

A private pair {u,v} means that it is a two-vertex component of the
leave E: each endpoint has the other as its unique distinct vertex with
no common G-neighbor. The ambient leave can have other components of
any size. W103's PERFECT_MATCHING_LEAVE.md and PerfectLeave.lean at math-work
b5edec9482d89d10e85eec5fe331bc15922c546c derive the signed blocks for
regular hosts whose full leave is a perfect matching, and credit Parsons. The full
ambient leave is not assumed to be a matching here.

The edge uv belongs to G exactly when the original degree g_u is odd.
Indeed G[N_G(u)] has maximum degree one. Its isolated vertices are
precisely the neighbors of u having zero common neighbors with u.
There is at most one and its number has the parity of g_u. Applying
this at v also shows that the two endpoint degrees have the same parity.

Let a,b,c,d be the entries in row-major order of the cross adjacency
block of two different private pairs. From the commutator
    (AE−EA)_ij=(g_i−g_j)(1−A_ij)
given by A²=J+diag(g−1)−E (see W18, math-work a0088ed), opposite endpoint
parities force, modulo two,
    b+c=1+a=1+d,       a+d=1+b=1+c.
Thus a=d, b=c, and then a=b=c=d=1, which would contain a C4.
Consequently all private pairs in a graph share the same original parity.

If the common parity is even then each pair is independent in G.
The integer commutator at the missing edge between its endpoints forces
equal original degrees in the pair. Across two pairs the mod-two
commutator gives b=c and a=d. The all-one block is impossible, so the
two pairs have either no cross edges or a perfect matching between them.
There is always an absent cross edge; the integer commutator there gives
equal original degrees between the pairs. Write D for this common degree.
For the odd case, each original within-pair edge instead forces all
cross blocks zero. This is the odd-pair result in paired_leave_bound.py.

Collapse even private pairs to vertices, joining two when the cross
matching is present. This quotient has no K_{2,3}. If two vertices had
three distinct common neighbors, their three length-two paths lift
starting at one fixed endpoint of the first pair. Each such path has
a unique lift through the corresponding intermediate pair and can end
at just two endpoints of the last pair. Two paths ending at the same
endpoint would give a four-cycle in G. Thus for p pairs and quotient
degrees t_i, sum_i t_i(t_i−1)≤2p(p−1). The result permits components
outside the pairs; it gives a necessary condition rather than a Ramsey
solution.

The orders permitting even private pairs can also be classified exactly
when no restriction is imposed on degrees outside the pair. With even
positive endpoint degree D, existence on N vertices is equivalent to
    D>=4 and 2D+2 <= N <= D²+2.
At D=0 the unique order is N=2 (two isolated vertices). D=2 never occurs.

Write X=N_G(u) and Y=N_G(v). These two sets are disjoint, both of size D
and disjoint from u,v. Every other w has exactly one neighbor in X and
one in Y, since w has one common neighbor with each endpoint. The
resulting assignment w -> (x,y) is injective, since two vertices mapped
to the same cell would share both x and y. The empty cells in X times Y
are exactly the cross edges of the leave, hence their number is D²-N+2.
This gives both order bounds. G[X] and G[Y] are perfect matchings by
the neighborhood matching argument. Each x also has exactly one neighbor
in Y, and vice versa, so the cross edges form a perfect matching. If D=2,
these three matchings give a four-cycle on X union Y.

For any even D>=4 label X,Y by residues modulo D. Match X_0 to X_1,
X_2 to X_3, and so on. Match Y_1 to Y_2, ..., Y_{D-1} to Y_0, and
match each X_i to Y_i. Add the endpoint edges uX_i and vY_i. Distinct
X vertices have only u as a common neighbor, and distinct Y vertices
only v. An X_i,Y_j pair can acquire a common neighbor from the X or
Y matching, but never both, since the two matchings share no labelled
edge. The two endpoints have only one leave neighbor, namely each other.
Thus this is a C4-free graph on 2D+2 vertices. To fill any empty cell
(x,y), add one fresh vertex adjacent only to x and y. The new vertex
cannot lie on a four-cycle since x,y had no common neighbor before the
addition. No other cell acquires a common neighbor. The two endpoint
degrees and private pair persist, since the new vertex has a neighbor
in each of X,Y. Add any chosen number of the D²-2D empty cells. This
proves existence for every order in the stated interval. These examples
impose no lower bound on the other original degrees.

For positive odd endpoint degrees d and e, which may differ for a single
private pair, the exact interval is
    d+e <= N <= d*e+1.
Indeed uv is an edge of G. Put X=N_G(u) minus {v} and Y=N_G(v) minus
{u}. These disjoint sets have sizes d-1 and e-1; they prove the lower
bound. There are no X--Y edges because any such edge would close a
four-cycle with uv. In the full grid N_G(u) times N_G(v), the cell
(v,u) is empty since uv itself is a leave edge. Each of the N-2 other
vertices still occupies a different grid cell, so N-2 <= d*e-1.

For the converse, start with uv, attach all of X to u and all of Y
to v, and insert one perfect matching on X and one on Y. Either set
can be empty. The edge uv is a bridge between two collections of
triangles sharing their respective endpoints, so the graph is C4-free.
It is a private pair: a vertex in X shares its X-mate with u and shares
u with v; a vertex in Y obeys the same rule with u and v interchanged.
All (d-1)(e-1) cells of X times Y have zero codegree. Fill any number
with fresh degree-two vertices exactly as in the even construction.
The first and last orders are d+e and d+e+(d-1)(e-1)=d*e+1. This
includes d=1 or e=1, when the interval consists of one order.
Together with the even classification and the impossibility of mixed
parity, this characterizes every possible triple of endpoint degrees
and order for a single private pair.

More generally for every leave edge uv of a C4-free graph of order N,
with original degrees g and leave degrees l, the same injection on the
vertices covered by both endpoints gives the exact equality
    e_E(N_G(u),N_G(v))=g_u*g_v-N+l_u+l_v-|N_E(u) intersection N_E(v)|.
Each occupied cell has one witness outside u,v, counted among the vertices
covered by both. The two original neighborhoods are disjoint since uv is
a leave edge, so every empty cell represents one undirected leave edge.
In particular, a mutual pair of degree D cannot occur at N>D²+2.

Optional census: python private_pair_quotients.py /path/to/nauty/geng
Enumerates all connected simple C4-free graphs for n=2,...,10, without
fixing a degree sequence, and checks the pair restrictions on every graph.
The construction replays separately check all 425 odd degree-pair/order
instances with d,e in {1,3,5,7,9}, every intervening order for the five
positive even degrees from 4 through 12, and the disconnected D=0 case.
"""
from collections import Counter
from itertools import combinations
import json
import subprocess
import sys


def decode(code):
    n = ord(code[0])-63
    rows = [0]*n
    edge = 0
    for j in range(n):
        for i in range(j):
            if (ord(code[1+edge//6])-63) >> (5-edge%6) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            edge += 1
    return rows


def check(rows):
    n = len(rows)
    leave = [0]*n
    for i, j in combinations(range(n), 2):
        count = (rows[i] & rows[j]).bit_count()
        assert count <= 1
        if count == 0:
            leave[i] |= 1 << j
            leave[j] |= 1 << i
    pairs = [(i, j) for i, j in combinations(range(n), 2)
             if leave[i] == 1 << j and leave[j] == 1 << i]
    parities = set()
    for i, j in pairs:
        adjacency = (rows[i] >> j) & 1
        d, e = rows[i].bit_count(), rows[j].bit_count()
        assert d % 2 == adjacency == e % 2
        if adjacency:
            assert d+e <= n <= d*e+1
        else:
            assert d == e
            assert (d == 0 and n == 2) or (d >= 4 and 2*d+2 <= n <= d*d+2)
        parities.add(adjacency)
    assert len(parities) <= 1
    if not pairs:
        return "no_pairs", 0, 0
    odd = 1 in parities
    if not odd:
        assert len({rows[i].bit_count() for pair in pairs for i in pair}) == 1
    quotient = [0]*len(pairs)
    for left, right in combinations(range(len(pairs)), 2):
        u, v = pairs[left]
        x, y = pairs[right]
        a, b = [(rows[u] >> j) & 1 for j in (x, y)]
        c, d = [(rows[v] >> j) & 1 for j in (x, y)]
        assert a == d and b == c and a+b <= 1
        if odd:
            assert a+b == 0
        if a+b:
            quotient[left] |= 1 << right
            quotient[right] |= 1 << left
    assert all((quotient[i] & quotient[j]).bit_count() <= 2
               for i, j in combinations(range(len(pairs)), 2))
    return ("odd" if odd else "even"), len(pairs), sum(q.bit_count() for q in quotient)//2



def check_order_interval(degree):
    # Vertex 0 sees all of X, vertex 1 sees all of Y.
    rows = [0]*(2*degree+2)
    def edge(i, j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    def x(i):
        return 2+i
    def y(i):
        return 2+degree+i
    for i in range(degree):
        edge(0, x(i))
        edge(1, y(i))
        edge(x(i), y(i))
    for i in range(0, degree, 2):
        edge(x(i), x(i+1))
        edge(y(i+1), y((i+2) % degree))
    empty = [(x(i), y(j)) for i in range(degree) for j in range(degree)
             if not rows[x(i)] & rows[y(j)]]
    assert len(empty) == degree**2-2*degree
    orders = []
    for step in range(len(empty)+1):
        label, pairs, _ = check(rows)
        assert label == "even" and pairs >= 1 and not rows[0] & rows[1]
        assert all((rows[0]&r).bit_count() == (rows[1]&r).bit_count() == 1
                   for r in rows[2:])
        orders.append(len(rows))
        if step < len(empty):
            i, j = empty[step]
            assert not rows[i] & rows[j]
            last = len(rows)
            rows.append(0)
            edge(i, last)
            edge(j, last)
    assert orders == list(range(2*degree+2, degree**2+3))
    return [orders[0], orders[-1]]


def check_odd_order_interval(d, e):
    """Build every order in the stated interval and test all codegrees."""
    assert d >= 1 and e >= 1 and d % 2 == e % 2 == 1
    x_layer = range(2, d+1)
    y_layer = range(d+1, d+e)
    rows = [0]*(d+e)

    def edge(i, j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i

    edge(0, 1)
    for endpoint, layer in enumerate((x_layer, y_layer)):
        for vertex in layer:
            edge(endpoint, vertex)
        for i in range(0, len(layer), 2):
            edge(layer[i], layer[i+1])

    cells = [(x, y) for x in x_layer for y in y_layer]
    for step in range(len(cells)+1):
        assert len(rows) == d+e+step
        label, pairs, _ = check(rows)
        assert label == "odd" and pairs >= 1
        assert rows[0].bit_count() == d and rows[1].bit_count() == e
        assert not rows[0] & rows[1]
        assert all((rows[0] & row).bit_count() == (rows[1] & row).bit_count() == 1
                   for row in rows[2:])
        if step < len(cells):
            x, y = cells[step]
            assert not rows[x] & rows[y]
            vertex = len(rows)
            rows.append(0)
            edge(x, vertex)
            edge(y, vertex)
    assert len(rows) == d*e+1
    return len(cells)+1


def census(geng):
    counts = Counter()
    examples = {}
    for n in range(2, 11):
        data = subprocess.check_output([geng, "-qcf", str(n)], text=True)
        for code in data.splitlines():
            label, pairs, edges = check(decode(code))
            counts[label] += 1
            if label == "even":
                examples.setdefault("even_private_pair", code)
            if label == "even" and edges and 2*pairs < n:
                examples.setdefault("partial_even_with_matching", code)
    assert counts["odd"] and counts["even"]
    assert check([0, 0]) == ("even", 1, 0)
    even_intervals = {d: check_order_interval(d) for d in (4, 6, 8, 10, 12)}
    even_orders = sum(hi-lo+1 for lo, hi in even_intervals.values())
    odd_degrees = [1, 3, 5, 7, 9]
    odd_orders = sum(check_odd_order_interval(d, e) for d in odd_degrees for e in odd_degrees)
    assert even_orders == 285 and odd_orders == 425
    return dict(counts=dict(counts), total=sum(counts.values()), examples=examples,
                order_intervals=even_intervals, even_orders_checked=even_orders,
                odd_degrees=odd_degrees, ordered_odd_degree_pairs=len(odd_degrees)**2,
                odd_orders_checked=odd_orders, zero_degree_order=2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(census(sys.argv[1]), indent=2))
