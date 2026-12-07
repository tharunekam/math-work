"""Exact leave tests at k=4, N=16 for Erdős 552(ii).

Usage: python cubic16_audit.py /path/to/nauty/geng
Dependencies: Python 3, SymPy, and nauty geng (tested with 2.9.3).
Source of geng: https://users.cecs.anu.edu.au/~bdm/nauty/

For a connected cubic candidate leave L, the proposed adjacency square is
M=3I+J−L. The constant eigenvalue is 16. On the zero-sum space H one has
M=3I−L, whose determinant is 16 times the spanning-tree count tau. Therefore
tau must be a square. This is an exact integer test.

Let f^m range over rational irreducible factors of the characteristic polynomial
of L on H. There is no factor x−3 since L is connected. If f(3−y²) is irreducible
over Q, a rational square root requires even m; it contributes zero to the
trace. Otherwise the two irreducible monic factors exchanged by negation have
degree deg f. If the sum of the roots of one is t, their total contribution
to the trace must be (2j−m)t for some 0≤j≤m. These conditions follow by
conjugating roots over Q and counting them in a putative characteristic
polynomial. Positive definiteness of 3I−L on H excludes the repeated zero
case. The trace on H must be −4 since the full adjacency has diagonal zero
and has eigenvalue 4 on the constants. These are rational spectral tests.

At each odd prime p, a nonsquare 3−lambda requires even nullity of L−lambda I:
the eigenspace lies in H as lambda differs from the row sum 3. Adjacency
preserves it and squares there to that nonsquare scalar. The determinant on
an odd-dimensional space cannot be the square of a determinant in this case.

Results for every connected cubic leave on 16 vertices. Of 4060 graphs, 40
pass the spanning-tree test. Of these, 19 survive the linear-eigenspace test
at the ten primes from 3 to 31, and 8 survive the rational factor and trace
tests. Only 7 survive both. The graph6 string O???EA_E@IGcW_c_BO?W_ passes
the rational tests and fails at p=3: its 1-eigenspace has dimension 3, while
3−1=2 is a nonsquare. Its spanning-tree count is 160000. Its allowed rational
trace totals range from −8 to 8 in steps of 2. This specific graph therefore
separates the modular test from even a rational trace test.

A separate enumeration of all connected 4-regular C4-free hosts on 16 vertices
gives one isomorphism class; its leave is disconnected. A component of any
such host contains ≥1+4(4−1)=13 vertices by counting length-two walks from
a vertex to distinct other vertices, so disconnected hosts cannot occur at
order 16. Consequently none of the seven residual connected leaves is realized.
This finite classification does not decide the unbounded prize statement.
"""
import hashlib
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys

import sympy as sp
from sympy.polys.matrices import DomainMatrix

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
WITNESS = "O???EA_E@IGcW_c_BO?W_"


def decode_graph6(code):
    n = ord(code[0]) - 63
    assert n == 16
    bits = [((ord(c) - 63) >> i) & 1 for c in code[1:] for i in reversed(range(6))]
    rows = [[0] * n for _ in range(n)]
    idx = 0
    for j in range(n):
        for i in range(j):
            rows[i][j] = rows[j][i] = bits[idx]
            idx += 1
    return sp.Matrix(rows)


def laplacian_cofactor(leave):
    # The grounded Laplacian is positive definite, so every leading pivot is nonzero.
    n = leave.rows - 1
    a = [[3*int(i == j) - int(leave[i, j]) for j in range(n)] for i in range(n)]
    previous = 1
    for i in range(n-1):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1, n):
            for k in range(i+1, n):
                value = pivot*a[j][k]-a[j][i]*a[i][k]
                a[j][k], remainder = divmod(value, previous)
                assert remainder == 0
        previous = pivot
    return a[-1][-1]


def traces(leave):
    x, y = sp.symbols("x y")
    polynomial = sp.Poly(leave.charpoly(x).as_expr(), x).exquo(sp.Poly(x-3, x))
    values = {0}
    for factor, multiplicity in polynomial.factor_list()[1]:
        candidate = sp.Poly(factor.as_expr().subs(x, 3-y*y), y).monic()
        parts = candidate.factor_list()[1]
        assert all(m == 1 for _, m in parts)
        if len(parts) == 1:
            if multiplicity % 2:
                return set()
            continue
        assert len(parts) == 2
        g, h = (item.monic() for item, _ in parts)
        assert g.degree() == h.degree() == factor.degree()
        assert sp.Poly(g.as_expr().subs(y, -y), y).monic() == h
        trace = -g.all_coeffs()[1]
        values = {v + (2*j-multiplicity)*trace for v in values
                  for j in range(multiplicity+1)}
    return values


def obstruction(leave, primes):
    n = leave.rows
    for p in primes:
        squares = {r*r % p for r in range(p)}
        for lam in range(p):
            if (3-lam) % p in squares:
                continue
            shifted = DomainMatrix.from_Matrix(leave-lam*sp.eye(n))
            nullity = n-shifted.convert_to(sp.GF(p)).rank()
            if nullity % 2:
                return p, lam, nullity
    return None


def generate(geng, flags):
    data = subprocess.check_output([geng, flags, "16"])
    return data.decode("ascii").splitlines(), hashlib.sha256(data).hexdigest()


def main(geng):
    candidates, input_hash = generate(geng, "-cd3D3")
    passed_square = passed_modular = passed_rational = passed_both = 0
    survivors = []
    witness_seen = False
    for code in candidates:
        leave = decode_graph6(code)
        tau = laplacian_cofactor(leave)
        if isqrt(tau)**2 != tau:
            continue
        assert (3*sp.eye(16)-leave)[:15, :15].det(method="domain-ge") == tau
        passed_square += 1
        bad = obstruction(leave, PRIMES)
        options = traces(leave)
        passed_modular += int(bad is None)
        passed_rational += int(-4 in options)
        if bad is None and -4 in options:
            passed_both += 1
            survivors.append(code)
        if code == WITNESS:
            assert tau == 160000 and bad == (3, 1, 3)
            assert options == set(range(-8, 9, 2))
            witness_seen = True
    hosts, host_hash = generate(geng, "-cfd4D4")
    assert len(hosts) == 1
    adjacency = decode_graph6(hosts[0])
    realized = 3*sp.eye(16)+sp.ones(16)-adjacency**2
    assert set(realized) == {0, 1} and realized.diagonal() == sp.zeros(1, 16)
    components = realized.connected_components()
    assert len(components) > 1
    assert witness_seen
    counts = [len(candidates), passed_square, passed_modular, passed_rational, passed_both]
    assert counts == [4060, 40, 19, 8, 7]
    print(json.dumps(dict(connected=counts[0], square=counts[1], modular=counts[2],
                          rational_trace=counts[3], both=counts[4], survivors=survivors,
                          unique_host=hosts[0],
                          realized_leave_component_sizes=sorted(map(len, components)),
                          cubic_sha256=input_hash, host_sha256=host_hash), indent=2))


if __name__ == "__main__":
    main(str(Path(sys.argv[1]).resolve()))
