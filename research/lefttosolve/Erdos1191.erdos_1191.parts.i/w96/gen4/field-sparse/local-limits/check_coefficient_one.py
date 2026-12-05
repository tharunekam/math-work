"""Classify coefficient-one dyadic prefixes on prime-field unit-affine Ruzsa graphs."""
from functools import lru_cache
from itertools import combinations
from math import gcd
import argparse
import json


def polynomial(m):
    # Ascending coefficients of (T^m - m*T + m-1)/(T-1)^2.
    return list(range(m - 1, 0, -1))


def times_x(vec, monic):
    return [(vec[i-1] if i else 0) - vec[-1]*monic[i] for i in range(len(vec))]


def det(matrix):
    """Exact Bareiss elimination with row pivoting."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n-1):
        pivot_row = next((r for r in range(k,n) if a[r][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num = pivot*a[i][j] - a[i][k]*a[k][j]
                assert num % previous == 0
                a[i][j] = num // previous
        previous = pivot
    return sign*a[-1][-1]


def resultant(m,n):
    """Norm of P_n in the free ring Z[T]/P_m, in the monomial basis."""
    f = polynomial(m)
    v = [0] * (len(f)-1)
    for c in reversed(polynomial(n)):
        v = times_x(v, f)
        v[0] += c
    columns = []
    for _ in v:
        columns.append(v)
        v = times_x(v, f)
    return det([list(row) for row in zip(*columns)])


@lru_cache(maxsize=None)
def prime_factors(n):
    if n < 1:
        raise ValueError("Expected a positive integer")
    primes = []
    d = 2
    while d*d <= n:
        if n%d == 0:
            primes.append(d)
            while n%d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        primes.append(n)
    return tuple(primes)


def representatives(p, root):
    """Least nonnegative lift of every occupied field label, by CRT."""
    inverse = pow(root-1, -1, p)
    hits = []
    for a in range(p-1):
        residue = (pow(root,a,p)-1)*inverse % p
        x = a + (p-1)*((a-residue) % p)
        assert x%p == residue and x%(p-1) == a
        assert pow(root,x,p) == (1+(root-1)*x)%p
        hits.append(x)
    assert len({x%p for x in hits}) == p-1
    return sorted(hits)


def main(compare):
    primes = set()
    resultants = {}
    gcd_checks = 0
    for m in range(3,9):
        row = {n:abs(resultant(m,n)) for n in range(m+1,49)}
        assert all(row.values())
        resultants.update({(m,n):v for n,v in row.items()})
        for a,b in combinations(row.values(),2):
            primes.update(prime_factors(gcd(a,b)))
            gcd_checks += 1
    if compare:
        import sympy
        T = sympy.Symbol("T")
        polys = {m:sympy.Poly.from_list(list(range(1,m)),T) for m in range(3,49)}
        for (m,n),v in resultants.items():
            assert abs(int(sympy.resultant(polys[m],polys[n]))) == v

    passed = {k:[] for k in range(2,7)}
    largest_level = None
    for p in sorted(primes):
        for g in range(2,p):
            if any(pow(g,(p-1)//q,p)==1 for q in prime_factors(p-1)):
                continue
            if sum(pow(g,n,p)==(1+(g-1)*n)%p for n in range(9)) < 3:
                continue
            if sum(pow(g,n,p)==(1+(g-1)*n)%p for n in range(49)) < 5:
                continue
            hits = representatives(p,g)
            if compare:
                naive = [n for n in range(p*(p-1)) if pow(g,n,p)==(1+(g-1)*n)%p]
                assert naive == hits
            for k in range(7):
                if 2**k >= len(hits) or hits[2**k]>(k+1)*4**k:
                    break
                if k>=2:
                    passed[k].append([p,g])
                if k==5:
                    largest_level = [hits[2**i] for i in range(k+1)]
    assert passed[5] == [[37,35]] and not passed[6]
    p,g,v,t = 37,35,145,900
    assert gcd(v,p*(p-1)) == 1
    hits = representatives(p,g)
    assert all((v*(x+t))%p==pow(g,v*(x+t),p) for x in hits)
    assert len({x+y for i,x in enumerate(hits) for y in hits[i:]}) == len(hits)*(len(hits)+1)//2
    print(json.dumps({"resultants":len(resultants),"gcd_tests":gcd_checks,
          "possible_primes":sorted(primes),"passing_normalized_pairs":passed,
          "sharp_horizon":5,"sharp_prefix_ranks":largest_level,
          "generator":g,"inverse_multiplier":v,"rotation":t},sort_keys=True,indent=2))


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sympy",action="store_true",help="cross-check every resultant and lift list independently")
    main(cli.parse_args().sympy)
