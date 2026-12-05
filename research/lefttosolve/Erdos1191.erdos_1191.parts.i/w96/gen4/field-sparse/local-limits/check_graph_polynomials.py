"""Independent H15 replay by polynomial gcd and factorization over F_p (SymPy)."""
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import (
    gf_add_ground, gf_factor_sqf, gf_gcd, gf_mul, gf_pow_mod,
)


def coeffs(terms, p):
    a = [0] * (max(terms) + 1)
    for degree, coefficient in terms.items():
        a[-degree - 1] = coefficient % p
    return a


def equation(d, n, p):
    # The two positive marks d and n share a nonzero normalized slope.
    assert d != n
    return coeffs({n: d, d: -n, 0: n - d}, p)


def field_roots_poly(f, p):
    # gcd(f, T^(p-1)-1) is squarefree and splits into linear factors.
    unit_test = gf_add_ground(gf_pow_mod([1, 0], p - 1, f, p, ZZ), -1, p, ZZ)
    return gf_gcd(f, unit_test, p, ZZ)


def check(p=33287, coefficient=5):
    bound1, bound2, bound3 = coefficient, 8 * coefficient, 48 * coefficient
    assert bound3 < p
    first_count = 0
    eligible = set()
    for d in range(1, bound1 + 1):
        forbidden = coeffs({d: 1, 0: -1}, p)
        for n in range(1, d):
            forbidden = gf_mul(forbidden, equation(d, n, p), p, ZZ)
        # Count each first-level parameter at its least positive mark.
        first_count += p - 1 - (len(field_roots_poly(forbidden, p)) - 1)
        for n in range(d + 1, bound2 + 1):
            g = field_roots_poly(equation(d, n, p), p)
            if len(g) <= 1:
                continue
            _, factors = gf_factor_sqf(g, p, ZZ)
            for linear in factors:
                assert len(linear) == 2 and linear[0] == 1
                root = int(-linear[1] % p)
                rise = (pow(root, d, p) - 1) % p
                if rise:
                    slope = rise * pow(d, -1, p) % p
                    eligible.add((root, slope))
    max_points = 0
    third = 0
    for root, slope in eligible:
        points = sum(pow(root, n, p) == (1 + n*slope) % p for n in range(bound3 + 1))
        max_points = max(max_points, points)
        third += points >= 5
    result = [first_count, len(eligible), third]
    print(f"Polynomial-gcd counts {result}, last-window conditional maximum {max_points}")
    return result, max_points


if __name__ == "__main__":
    assert check() == ([166417, 181, 0], 4)
