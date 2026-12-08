"""Reproduce the prime obstruction and its entire orbit of dyadic levels."""
import json
from math import gcd, isqrt, prod


def factor(n):
    """Complete factorization by integer trial division."""
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors[n] = 1
    return factors


def exact_order(base, modulus, order):
    divisors = factor(order)
    assert prod(p**e for p, e in divisors.items()) == order
    assert gcd(base, modulus) == 1 and pow(base, order, modulus) == 1
    residues = {p: pow(base, order // p, modulus) for p in divisors}
    assert all(r != 1 for r in residues.values())
    return {'base': base, 'modulus': modulus, 'order': order,
            'factorization': divisors, 'proper_quotient_residues': residues}


q = 22_083_602_683
assert factor(q) == {q: 1} and factor(17) == {17: 1}
residue = pow(53, 2**24, 2*q)
assert residue == 2*q - 3
assert q + 1 == 17 * 1_299_035_452 and 17 + 1 == 2 * 9
order53 = exact_order(53, q, q-1)
# This second primitive root provides a Lucas certificate for the same prime.
lucas = exact_order(3, q, q-1)
assert all(gcd(x-1, q) == 1 for x in lucas['proper_quotient_residues'].values())
odd = (q-1) // 2
assert odd % 2 == 1
period = 36_137_304
ord2 = exact_order(2, odd, period)
assert (53 + 3) % q != 0  # level zero
print(json.dumps({'q': q, 'trial_division_limit': isqrt(q), 'two_q': 2*q,
    'residue_mod_two_q': residue, 'q_plus_one_divided_by_17': (q+1)//17,
    'ordinary_terminal': 17, 'square_divisor_of_ordinary_terminal_successor': 9,
    'order_of_53': order53, 'Lucas_certificate_base_3': lucas,
    'order_of_2_mod_odd_part': ord2,
    'dyadic_levels': {'modulus': period, 'residue': 24}}, indent=2))
