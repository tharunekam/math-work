"""Forced eigenvalues from mutually private leave pairs in a C4-free graph.

Let E join distinct vertices with no common neighbor in a finite simple
C4-free graph G. Suppose p>=2 components of E are isolated edges with
both endpoints of odd degree in G. The proof in paired_leave_bound.py
shows that their 2p endpoints induce the original matching and all have
the same odd degree D. If D>3, the characteristic polynomial of the
original adjacency A is divisible over Z by
    (x²−D)^p (x²−(D−2))^(p−1).
The adjacency H after deleting the endpoints has characteristic
polynomial divisible by (x−1)^p (x+1)^(p−1).
The 22-vertex example below attains the original-graph multiplicities.

Write P for the 2p-by-2p matrix interchanging the endpoints of each pair
and B for the endpoint-to-outside zero-one incidence. In endpoint-first
order, A has diagonal blocks P,H and off-diagonal blocks B,Bᵀ. Counting
common neighbors gives the exact matrix identities
    B Bᵀ=(D−2)I+J−P,       B H=J−P B.
Indeed each endpoint sees D−1 external vertices, its partner has no
common neighbor with it, and any two other endpoints share exactly one
external vertex. Each endpoint and every external vertex have exactly
one common neighbor. The PB term counts the contributions of endpoints.

Let W− consist of vectors (a1,−a1,...,ap,−ap), of dimension p, and W+
consist of vectors (a1,a1,...,ap,ap) with sum_i ai=0, of dimension p−1.
These real subspaces are orthogonal to the all-ones vector. Their P
eigenvalues s are −1 and +1 respectively. The Gram identity shows Bᵀ
is injective on each, with squared norm ratio D−2−s>0. Their images are
orthogonal. The second identity gives H Bᵀw=−s Bᵀw. For every basis
vector w in either space, A preserves the two-dimensional span of
(w,0) and (0,Bᵀw), on which its matrix in this order is
    [[s,D−2−s],[1,−s]].
It has characteristic polynomial x²−(D−1−s). These planes form a direct
sum, giving the stated divisors. Division by a monic integer polynomial
agrees over the integers and reals. This proof assumes no regularity
outside the endpoints. It gives conditional spectral restrictions, and
does not classify every graph at a general Ramsey order.

Replay uses Python 3, SymPy, and paired_leave_bound.py in this directory.
The labelled example is the McKay c4_n22e52 sparse6 graph used there:
https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_n22e52.s6
"""
import json
import sympy as sp

from paired_leave_bound import check, decode_record


def audit(rows):
    pairs = check(rows)
    endpoints = [vertex for pair in pairs for vertex in pair]
    outside = sorted(set(range(len(rows))) - set(endpoints))
    p = len(pairs)
    degree = rows[endpoints[0]].bit_count()
    assert p >= 2 and degree > 3
    adjacency = sp.Matrix(len(rows), len(rows), lambda i, j: (rows[i] >> j) & 1)
    swap = adjacency.extract(endpoints, endpoints)
    incidence = adjacency.extract(endpoints, outside)
    external = adjacency.extract(outside, outside)
    assert swap == sp.diag(*([sp.Matrix([[0, 1], [1, 0]])] * p))
    assert incidence * incidence.T == (degree - 2)*sp.eye(2*p) + sp.ones(2*p) - swap
    assert incidence * external == sp.ones(2*p, len(outside)) - swap * incidence

    x = sp.symbols("x")
    full_poly = sp.Poly(adjacency.charpoly(x).as_expr(), x)
    external_poly = sp.Poly(external.charpoly(x).as_expr(), x)
    full_factor = sp.Poly((x**2-degree)**p * (x**2-degree+2)**(p-1), x)
    external_factor = sp.Poly((x-1)**p * (x+1)**(p-1), x)
    remaining = full_poly.exquo(full_factor)
    external_poly.exquo(external_factor)
    assert sp.gcd(remaining, full_factor).degree() == 0
    return dict(vertices=len(rows), pairs=p, endpoint_degree=degree,
                original_divisor=str(sp.factor(full_factor.as_expr())),
                external_divisor=str(sp.factor(external_factor.as_expr())),
                original_multiplicities_exact=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = decode_record(':U__@_bbC`CaD`EdFG_BgHIeFIaCJeKaLM_HMbGNcLOfKPQdMN`QRS')
    print(json.dumps(audit(rows), indent=2))
