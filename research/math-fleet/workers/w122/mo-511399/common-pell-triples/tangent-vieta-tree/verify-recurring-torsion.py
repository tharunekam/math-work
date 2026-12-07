"""Exact rational torsion-parameter coverage and the eight residual fibers."""
from functools import lru_cache
import json

import sympy as sp

r, u, w = sp.symbols("r u w")


def polynomial(value):
    return sp.Poly(value, r, domain=sp.ZZ)


def verify_marked_quartic_map():
    b, c, d, e = -r, -2, 2*r-1, r
    field = u**4 + b*u**3 + c*u*u + d*u + e
    constant = c-b*b/4
    ordinate = b**3/8-b*c/2+d
    first = 2*w+2*u*u+b*u+constant
    x = first-constant
    y = 2*first*u+b*first/2+ordinate
    right = x**3+c*x*x+(b*d-4*e)*x+d*d+b*b*e-4*c*e
    assert sp.rem(sp.expand(y*y-right), w*w-field, w) == 0
    assert sp.expand(-constant-(r*r/4+2)) == 0
    assert sp.expand(-ordinate-(r**3-8*r+8)/8) == 0


def verify_division_polynomials():
    # Scaling x by 4 and y by 8 gives integral coefficients and the same orders.
    a2 = -8
    a4 = -32*r*r-48*r
    a6 = 64*r**3+256*r*r+256*r+64
    x, y = r*r+8, r**3-8*r+8
    assert sp.expand(y*y-x**3-a2*x*x-a4*x-a6) == 0
    b2, b4, b6 = 4*a2, 2*a4, 4*a6
    b8 = 4*a2*a6-a4*a4
    third = polynomial(3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8)
    fourth = polynomial(
        2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x
        +(b2*b8-b4*b6)*x+b4*b8-b6*b6
    )
    fourth_power = polynomial((2*y)**4)

    @lru_cache(None)
    def division(n):
        # Odd n returns psi_n. Even n returns psi_n/(2y).
        if n == 0:
            return polynomial(0)
        if n in (1, 2):
            return polynomial(1)
        if n == 3:
            return third
        if n == 4:
            return fourth
        m = n//2
        if n % 2:
            first = division(m+2)*division(m)**3
            second = division(m-1)*division(m+1)**3
            return (
                fourth_power*first-second
                if m % 2 == 0 else first-fourth_power*second
            )
        return division(m)*(
            division(m+2)*division(m-1)**2
            - division(m-2)*division(m+1)**2
        )

    results = []
    for order in range(3, 26, 2):
        value = division(order).primitive()[1]
        assert not value.is_zero
        roots = set()
        while value.nth(0) == 0:
            roots.add(0)
            value = value.exquo(polynomial(r))
        while value.eval(4) == 0:
            roots.add(4)
            value = value.exquo(polynomial(r-4))
        expected = {0, 4} if order % 3 == 0 else set()
        assert roots == expected
        constant = abs(int(value.nth(0)))
        leading = abs(int(value.LC()))
        # The rational-root theorem gives this complete finite candidate set.
        candidates = {
            (sign*int(numerator), int(denominator))
            for numerator in sp.divisors(constant)
            for denominator in sp.divisors(leading)
            if sp.gcd(numerator, denominator) == 1
            for sign in (-1, 1)
        }
        for prime in (29, 31, 37, 41, 43):
            coefficients = [int(v) % prime for v in value.all_coeffs()]
            allowed = set()
            for residue in range(prime):
                result = 0
                for coefficient in coefficients:
                    result = (result*residue+coefficient) % prime
                if result == 0:
                    allowed.add(residue)
            assert all(denominator % prime for _, denominator in candidates)
            candidates = {
                (numerator, denominator)
                for numerator, denominator in candidates
                if numerator % prime * pow(denominator, -1, prime) % prime in allowed
            }
            if not candidates:
                break
        assert not candidates, (order, candidates)
        results.append([order, sorted(roots)])
    return results


def verify_residual_fibers():
    phi = u*u-u-1
    results = []
    for parameter in (0, 4):
        field = (u+1)*phi*(u-parameter)
        if parameter == 0:
            first, second, norm = u*u-1, sp.Integer(1), sp.Integer(1)
            unit_first = 2*u**3-2*u*u-2*u+1
            unit_second = 2*u-2
        else:
            first, second, norm = (u+1)*(u-3), sp.Integer(1), sp.Integer(5)
            unit_first = (2*u**3-10*u*u+6*u+13)/5
            unit_second = (2*u-6)/5
        assert sp.expand(unit_first**2-field*unit_second**2-1) == 0
        for exponent in range(4):
            n = 1+3*exponent
            assert sp.expand(first**2-field*second**2-norm*(u+1)) == 0
            p, remainder = sp.div(first, u+1, u)
            assert remainder == 0
            target = u**3*p*p/norm+1-u*u
            residual, remainder = sp.div(target, phi, u)
            assert remainder == 0
            residual = sp.Poly(residual, u)
            assert sp.gcd(residual, residual.diff()).degree() == 0
            assert residual.degree() == 2*n+1
            results.append([parameter, n, residual.degree()])
            first, second = (
                sp.expand(first*unit_first+field*second*unit_second),
                sp.expand(first*unit_second+second*unit_first),
            )
    assert len(results) == 8
    return results


def main():
    verify_marked_quartic_map()
    print(json.dumps({
        "rational_torsion_parameters": verify_division_polynomials(),
        "squarefree_residual_fibers": verify_residual_fibers(),
    }))


if __name__ == "__main__":
    main()
