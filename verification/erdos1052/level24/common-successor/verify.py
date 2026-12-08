"""Verify the finite arithmetic in the common-component successor argument."""
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % divisor for divisor in range(2, isqrt(n) + 1))


def residue_of_h(modulus):
    # X+3 is divisible by 28. A residue modulo 28m recovers H modulo m.
    x = pow(53, 2**24, 28 * modulus)
    quotient, rem = divmod(x + 3, 28)
    assert rem == 0
    return quotient % modulus


for prime in [3, 7, 53, 20627, 82507]:
    assert is_prime(prime)
for modulus, residue in [(2, 1), (3, 1), (7, 2), (53, 2), (82507, 82506)]:
    assert residue_of_h(modulus) == residue
    print(f'H mod {modulus} = {residue}')
assert pow(53, 2**24, 2310196) == 2310165
assert 82507 + 1 == 4 * 20627
assert 20627 + 1 == 4 * 27 * 191
print('82507 and 20627 are prime; 82507+1=4*20627; 20627+1=4*27*191')
