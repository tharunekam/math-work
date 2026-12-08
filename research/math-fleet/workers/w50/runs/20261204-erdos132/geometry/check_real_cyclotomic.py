"""Audit the four rational-shell matches in the maximal real cyclotomic fields.

Only the Python standard library is needed. No data or code from the
ordinary-cyclotomic-field enumerator is used in the calculation.
"""
import argparse
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, lcm
import json
from pathlib import Path


def trim(coeffs):
    while coeffs and not coeffs[-1]:
        coeffs.pop()
    return coeffs


def sub(p, q):
    r = [0] * max(len(p), len(q))
    for i, x in enumerate(p):
        r[i] += x
    for i, x in enumerate(q):
        r[i] -= x
    return trim(r)


def divmod_monic(p, q):
    assert q[-1] == 1
    r = list(p)
    quotient = [0] * max(0, len(r)-len(q)+1)
    while len(r) >= len(q):
        lead = r[-1]
        k = len(r)-len(q)
        quotient[k] = lead
        for i, coeff in enumerate(q):
            r[k+i] -= lead*coeff
        trim(r)
    return quotient, r


@cache
def factors(n):
    return [q for q in range(1, n+1) if n % q == 0]


@cache
def phi(n):
    return sum(gcd(j, n) == 1 for j in range(1, n+1))


@cache
def real_minimal(n):
    """The minimal polynomial of 2 cos(2 pi/n), with integral coefficients."""
    assert n >= 3
    # Odd n = 2s+1: 1 + sum_{j=1}^s (z^j+z^-j).
    # Even n = 2s: U_{s-1}(X/2). Both products contain one factor
    # for each nontrivial conjugate pair except the real directions.
    if n % 2:
        p, q = [2], [0, 1]
        whole = [1]
        for _ in range(n//2):
            whole = sub(whole, [-x for x in q])
            p, q = q, sub([0]+q, p)
    else:
        p, q = [], [1]
        for _ in range(n//2-1):
            p, q = q, sub([0]+q, p)
        whole = q
    for d in factors(n):
        if 2 < d < n:
            whole, rem = divmod_monic(whole, real_minimal(d))
            assert not rem
    assert len(whole)-1 == phi(n)//2
    return whole


@cache
def real_traces(n):
    f = real_minimal(n)
    d = len(f)-1
    def vector(p):
        r = divmod_monic(p, f)[1]
        return tuple(r+[0]*(d-len(r)))
    p, q = vector([2]), vector([0, 1])
    table = []
    for _ in range(n):
        table.append(p)
        p, q = q, vector(sub([0]+list(q), p))
    assert p == table[0] and q == table[1]
    return table


def root(x):
    if x < 0:
        return None
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return Fraction(a, b) if a*a == x.numerator and b*b == x.denominator else None


def quadratic_roots(A, B, C):
    if not A:
        if B:
            return {-C/B}
        assert C, "unexpected identically zero polynomial"
        return set()
    disc = root(B*B-4*A*C)
    return set() if disc is None else {(-B+t*disc)/(2*A) for t in (-1,1)}


def intersect(x, x2, y):
    """Solve x²+2a*x+a²=h*y by RREF and a rational parabola intersection."""
    # Unknowns in order are a², a, h. Keep an independent pivot basis
    # over Q and reduce every remaining coordinate against that basis.
    basis = {}
    for i in range(len(x)):
        row = list(map(Fraction, [int(i==0), 2*x[i], -y[i], -x2[i]]))
        for p in sorted(basis):
            if row[p]:
                row = [a-row[p]*b for a,b in zip(row,basis[p])]
        piv = next((i for i in range(3) if row[i]), None)
        if piv is None:
            if row[3]:
                return []
            continue
        row = [a/row[piv] for a in row]
        for p, old in basis.items():
            if old[piv]:
                basis[p] = [a-old[piv]*b for a,b in zip(old,row)]
        basis[piv] = row
    assert 0 in basis and 1 in basis   # x is irrational
    if 2 in basis:
        h = basis[2][3]
        if basis[0][3] != basis[1][3]**2:
            return []
        candidates = [(basis[1][3], h)]
    else:
        A, B = basis[0][3], -basis[0][2]
        C, D = basis[1][3], -basis[1][2]
        # a²=A+Bh and a=C+Dh.
        candidates = [(C+D*h,h) for h in quadratic_roots(D*D, 2*C*D-B, C*C-A)]
    result = set()
    for a, h in candidates:
        if h <= 0 or a+2 <= 0:
            continue
        # Recover radii as independent real rational roots of the same quadratic.
        roots = quadratic_roots(Fraction(1), -a-2, h)
        if not roots or roots == {1} or min(roots) <= 0:
            continue
        k,l = min(roots),max(roots)
        assert k+l == a+2 and k*l == h
        result.add((str(k),str(l)))
    return result


def compute():
    orders = sorted(set(factors(90)+factors(120)+factors(210)))
    orders = [n for n in orders if phi(n) > 2]
    counts, solutions = {}, []
    for n in orders:
        bound = 2*phi(n)
        count = 0
        for L in range(n, 2*bound**2+1, n):
            if phi(L) > bound:
                continue
            T = real_traces(L)
            x = T[L//n]
            x2 = list(T[2*(L//n) % L])
            x2[0] += 2
            # Enumerate unsigned w=z_L^t directly, independently of its order.
            for t in range(L//2+1):
                q = L//gcd(L,t)
                if lcm(n,q) != L:
                    continue
                y = list(T[t])
                y[0] += 2
                count += 1
                for k,l in intersect(x, x2, y):
                    solutions.append([n,q,t//(L//q),k,l])
        counts[str(n)] = count
    return {"directions_examined":sum(counts.values()),"directions_per_chord_order":counts,
            "matches_with_canonical_chord_exponent_one":sorted(solutions)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compare",type=Path,help="Compare exact directions and solutions with a prior receipt")
    args = parser.parse_args()
    answer = compute()
    if args.compare:
        earlier = json.loads(args.compare.read_text(encoding="utf-8"))
        assert all(earlier[key]==value for key,value in answer.items())
    print(json.dumps(answer,indent=2))
