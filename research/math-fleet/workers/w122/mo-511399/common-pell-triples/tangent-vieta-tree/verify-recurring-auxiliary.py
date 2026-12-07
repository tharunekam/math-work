"""Exact auxiliary identities, finite reductions, and twelve forced norm fibers."""
import json

import sympy as sp

u = sp.symbols("u")


def verify_fixed_quartic():
    phi = u*u-u-1
    field = (u*u-1)*phi
    assert sp.discriminant(field, u) == 20
    counts = []
    for prime in (3, 7):
        count = 2  # Both rational points at infinity are present.
        for residue in range(prime):
            value = int(field.subs(u, residue)) % prime
            count += sum(y*y % prime == value for y in range(prime))
        counts.append(count)
    assert counts == [6, 10]
    approximation = u*u-u/2-sp.Rational(9, 8)
    assert sp.expand(approximation**2-field-u/8-sp.Rational(17, 64)) == 0
    assert sp.expand((u*u-1)**2-field-u*(u*u-1)) == 0
    fourth = 16*u**4-16*u**3-24*u*u+8*u+9
    assert sp.gcd(fourth, sp.diff(fourth, u)) == 1
    assert fourth.subs(u, 1) != 0
    a = sp.cancel((phi*(sp.chebyshevt(3, u)/u)**2+u)/(u+1))
    assert sp.expand(a-(u-1)*fourth) == 0


def verify_forced_norm_fibers():
    results = []
    for n in range(1, 13):
        t = -2*n-1
        r = 1-t*t
        field = u*(u-r)
        first, second = u-1+t, sp.Integer(1)
        for _ in range(n):
            first, second = (
                sp.expand(((2*u-r)*first+2*field*second)/4),
                sp.expand((2*first+(2*u-r)*second)/4),
            )
        norm = sp.Rational(r*r, 16)**n*(t-1)**2
        assert sp.expand(first**2-field*second**2-norm*(1-u)) == 0
        assert second.subs(u, 0) == 0
        p, remainder = sp.div(second, u, u)
        assert remainder == 0
        residual = sp.Poly((u+1)**2*(u-r)*p*p/norm-1, u)
        assert sp.gcd(residual, residual.diff()).degree() == 0
        assert residual.degree() == 2*n+1
        results.append([n, residual.degree()])
    return results


if __name__ == "__main__":
    verify_fixed_quartic()
    print(json.dumps({"squarefree_forced_norm_fibers": verify_forced_norm_fibers()}))
