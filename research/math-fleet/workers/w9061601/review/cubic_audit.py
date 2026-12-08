"""Independent exact checks for the cubic arithmetic in the A075788 submission."""

import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp


SOURCE = Path(__file__).with_name("oeis-a075788.R1.H3.R1.H2.lean")
EXPECTED = "a4b569dbe6910794e0a29d9f5abb6a703308abfd5a3c22249c2317ea78aecb71"
ONE = (1, 0, 0)
SMALL = (-71, 7, 11)
LARGE = (9577, 2675, 1193)
P = 29


def multiply(left, right, modulus=None):
    """Convolve ordinary polynomials, then reduce high powers by t³ = 18 - 3t."""
    poly = [0] * 5
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            poly[i + j] += x * y
    for degree in (4, 3):
        poly[degree - 3] += 18 * poly[degree]
        poly[degree - 2] -= 3 * poly[degree]
    return tuple(n if modulus is None else n % modulus for n in poly[:3])


def modpow(base, exponent, modulus):
    result = ONE
    while exponent:
        if exponent % 2:
            result = multiply(result, base, modulus)
        base = multiply(base, base, modulus)
        exponent //= 2
    return result


def valuation(n):
    assert n > 0
    v = 0
    while n % P == 0:
        n //= P
        v += 1
    return v


def bracket_value(triple, low, high):
    a, b, c = triple
    bounds = [(b * low, b * high), (c * low**2, c * high**2)]
    return a + sum(min(pair) for pair in bounds), a + sum(max(pair) for pair in bounds)


def archimedean_check():
    t, a, b, c = sp.symbols("t a b c")
    polynomial = t**3 + 3*t - 18
    z = a + b*t + c*t**2
    norm = sp.resultant(polynomial, z, t)
    lean_norm = a**3 - 6*a*a*c + 3*a*b*b - 54*a*b*c + 9*a*c*c + 18*b**3 + 54*b*c*c + 324*c**3
    assert sp.expand(norm - lean_norm) == 0
    assert sp.expand(norm.subs(c, 0).subs(b, -b) - (a**3 + 3*a*b*b - 18*b**3)) == 0
    conjugate_real_twice = 2*a - b*t - c*(t**2 + 6)
    arch_expression = z * (conjugate_real_twice**2 + (3*t**2 + 12)*(b-c*t)**2)
    assert sp.rem(arch_expression - 4*norm, polynomial, t).expand() == 0
    adj = ((a-3*c)**2 - 18*b*c + 3*b**2, -a*b + 18*c**2, b*b-a*c+3*c*c)
    adj_poly = sum(coeff*t**i for i, coeff in enumerate(adj))
    assert sp.rem(z * adj_poly - norm, polynomial, t).expand() == 0
    assert multiply(SMALL, LARGE) == ONE
    evaluate = sp.lambdify((a, b, c), norm, modules="math")
    assert evaluate(*SMALL) == evaluate(*LARGE) == 1
    low, high = Fraction(2242245, 10**6), Fraction(2242246, 10**6)
    assert low**3 + 3*low < 18 < high**3 + 3*high
    lower_unit, upper_unit = bracket_value(LARGE, low, high)
    assert 1 < lower_unit <= upper_unit < 150**2

    # From |Re(z')| <= 1, |b-ct| <= 1, 2 <= t <= 9/4 and 1 <= z(t) <= 150:
    # |c| <= (300+2+3*(9/4))/(6*(2²+1)) < 11, then |b| <= 1+10*9/4 < 24,
    # and |a| <= 150+23*(9/4)+10*(9/4)² < 253. This is wider than Lean's 81 triples.
    box = itertools.product(range(-252, 253), range(-23, 24), range(-10, 11))
    survivors, norm_one_count = [], 0
    for coeffs in box:
        if evaluate(*coeffs) == 1:
            norm_one_count += 1
            l, h = bracket_value(coeffs, low, high)
            if l <= 150 and h >= 1:
                survivors.append(coeffs)
    assert survivors == [ONE]
    tight_box = [(8*k+j, 2*k+i, k) for k in range(9) for i in range(3) for j in (-1, 0, 1)]
    assert [v for v in tight_box if evaluate(*v) == 1] == [ONE]
    return {
        "resultant_norm_and_thue_form": True,
        "arch_identity_and_adjugate_symbolic_remainders": "zero",
        "inverse_product": multiply(SMALL, LARGE),
        "real_root_strict_rational_bracket": [str(low), str(high)],
        "large_unit_strict_rational_bracket": [str(lower_unit), str(upper_unit)],
        "broad_box_triples": 505*47*21,
        "broad_box_norm_one": norm_one_count,
        "broad_box_norm_one_in_upper_window": survivors,
        "lean_box_triples": len(tight_box),
    }


def padic_check(g):
    residues = [modpow(g, n, P)[2] for n in range(24)]
    assert [i for i, c in enumerate(residues) if not c] == [0]
    assert modpow(g, 24, P) == ONE
    raw = modpow(g, 24, P**2)
    digit = [(a-b)//P for a, b in zip(raw, ONE)]
    assert tuple((b+P*a) % P**2 for a, b in zip(digit, ONE)) == raw
    assert digit[2] % P
    # v_29(c(g^(24*m))) = 1 + v_29(m), including the first nonzero digit.
    x = ONE
    end = 24*P**2
    for n in range(1, end + 1):
        x = multiply(x, g, P**4)
        if n % 24:
            assert x[2] % P
        else:
            m = n//24
            k = valuation(m)
            assert x[2] % P**(k+2) == (P**(k+1) * (m//P**k) * digit[2]) % P**(k+2)
    for k in range(13):
        for m in range(1, P):
            modulus = P**(k+2)
            z = modpow(g, 24 * m * P**k, modulus)
            assert z[2] == (P**(k+1) * m * digit[2]) % modulus
    return {
        "quadratic_coordinates_mod29_for_exponents_0_through_23": residues,
        "first_digit_mod29_of_24th_power_minus_identity_over_29": digit,
        "consecutive_positive_exponents_checked": end,
        "valuation_checks_for_24_times_m_times_29_to_k": {"max_k": 12, "m": [1, P-1], "count": 13*(P-1)},
    }


if __name__ == "__main__":
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    assert digest == EXPECTED
    print(json.dumps({"source_sha256": digest, "archimedean": archimedean_check(),
                      "unitSmall": padic_check(SMALL), "unitLarge": padic_check(LARGE)}, indent=2))
