"""Exact independent verifier using the original 20 equations and tensor interpolation.

No floating point, SDP solver, determinant criterion, or symbolic algebra package.
Working directory can be anywhere; the certificate defaults beside this script.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial
from pathlib import Path
import argparse, hashlib, json

D = 10
I = range(D + 1)
HERE = Path(__file__).resolve().parent


def poly_add(a, b):
    return [(a[j] if j < len(a) else 0) + (b[j] if j < len(b) else 0)
            for j in range(max(len(a), len(b)))]


def poly_mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def mul_scalar(a, t):
    return [x*t for x in a]


@lru_cache(None)
def power(a, k):
    if k == 0:
        return [1]
    return poly_mul(power(a, k-1), a)


def interp(values, step=1):
    """Forward-difference interpolation on 0,step,...,d*step."""
    delta = list(values)
    pol, basis = [], [1]
    for j in I:
        pol = poly_add(pol, mul_scalar(basis, F(delta[0], factorial(j)*step**j)))
        delta = [b-a for a,b in zip(delta, delta[1:])]
        basis = poly_mul(basis, [-j*step, 1])
    return pol


def grid(m, n, u):
    """Scaled numerator V, evaluated directly by the physical-rank recurrence at u≤0."""
    z = F(m*n*u, 5)
    L, Q = {(0,0): F(1)}, F(1)
    for i in range(1,6):
        h = n-5+i
        for j in range(i):
            diag = (m-j)*h-(i-j)*z
            assert diag > 0
            rhs = h*L[i-1,j]
            if j:
                rhs += (m-j)*(h*L[i-1,j-1]+(i-j+1)*z*L[i,j-1])
            L[i,j] = rhs/diag
            Q *= diag
        L[i,i] = L[i-1,i-1]+z*L[i,i-1]/h
    return F(5**10, (m*n)**5)*Q*L[5,5]


def offsets():
    t = {(a,b):interp([grid(5+a,5+b,-k) for k in I], -1) for a,b in product(I, repeat=2)}
    t = {(i,k):interp([t[b,i][k] for b in I]) for i,k in product(I, repeat=2)}
    t = {(a,k):interp([t[i,k][a] for i in I]) for a,k in product(I, repeat=2)}
    assert all(z.denominator==1 for lst in t.values() for z in lst)
    C = {(a,b):[int(t[a,k][b]) for k in I] for a,b in product(I, repeat=2)}
    assert all(C[a,b]==C[b,a] for a,b in C)
    return C


def hom(row, numerator, denominator):
    """[W^l] D(W)^10 P(N(W)/D(W)), by polynomial multiplication."""
    out = []
    for k, val in enumerate(row):
        out = poly_add(out, mul_scalar(poly_mul(power(numerator,k),
                                                 power(denominator,D-k)), val))
    return out + [0]*(D+1-len(out))


def coord(interval):
    a,b = interval
    return ((a,1),(1,)) if b is None else ((a,b),(1,1))


def recalculate(C, patch):
    DX, DY = patch['domains']
    a,b = map(int,patch['mobius'].split('/'))
    B = patch['B']
    assert 0 < a < b
    T = {(j,k):hom([C[i,j][k] for i in I], *coord(DX)) for j,k in product(I, repeat=2)}
    U = {(p,k):hom([T[j,k][p] for j in I], *coord(DY)) for p,k in product(I, repeat=2)}
    rows, worst = {}, None
    for p,q in product(I, repeat=2):
        H = hom([U[p,k][q]*26**k*25**(D-k) for k in I], (a,b),(b,a))
        coeffs = poly_mul(B, H)
        gap = coeffs[0] - sum(abs(x) for x in coeffs[1:])
        assert gap > 0 and coeffs[0] > 0, (DX, DY, p, q, gap)
        rows[p,q] = coeffs
        item = (F(gap,coeffs[0]),p,q)
        worst = item if worst is None else min(worst,item)
    margin,p,q = worst
    return rows, dict(domains=patch['domains'],mobius=patch['mobius'],multiplier=B,
                      rows=len(rows),minimum_relative_gap=str(margin),minimizer=[p,q])


def check_cover(patches):
    pts = sorted(set(x for p in patches for dim in p['domains'] for x in dim if x is not None))
    assert pts[0] == 0
    test = sorted({*pts, *(F(a+b,2) for a,b in zip(pts,pts[1:])), pts[-1]+1})
    def inside(x, seg):
        return x>=seg[0] and (seg[1] is None or x<=seg[1])
    for x,y in product(test,repeat=2):
        assert any(inside(s,p['domains'][0]) and inside(t,p['domains'][1])
                   for p in patches for s,t in [(x,y),(y,x)]), (x,y)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('certificate', nargs='?', type=Path, default=HERE/'rank5-boxes.json')
    args=ap.parse_args()
    patches=json.loads(args.certificate.read_text())
    check_cover(patches)
    C=offsets()
    results=[]
    for p in patches:
        _, receipt=recalculate(C,p)
        results.append(receipt)
    print(json.dumps(dict(degree=[10]*3, independent_exact_recurrence_nodes=11**3,
        sha256=hashlib.sha256(args.certificate.read_bytes()).hexdigest(),
        tested_rows=sum(p['rows'] for p in results),patches=results),indent=2))


if __name__=='__main__':
    main()
