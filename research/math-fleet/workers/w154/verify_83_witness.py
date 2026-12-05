"""Independently verify two exact forbidden-divisor certificates for Erdős 1052."""

from math import isqrt


def verify_prime(q: int) -> None:
    assert q >= 2
    for divisor in range(2, isqrt(q) + 1):
        assert q % divisor != 0, (q, divisor)


def verify_witness(exponent: int, q: int) -> None:
    verify_prime(q)
    assert q > 53
    assert (2**exponent + 1) % q == 0
    assert q % 3 != 1 or q % 5 == 4
    # Exhaust the simultaneous congruences over a common period. For e = 166
    # and e = 498, 996 is a multiple of 2e, 4, 3, and 83.
    for a in range(996):
        if a % 4 == 2 and a % 83 == 0 and a % 3 == 0:
            assert a % (2 * exponent) == exponent
    print(f'e={exponent} q={q} trial divisors 2..{isqrt(q)} '
          f'2^e modulo q={pow(2, exponent, q)}, q modulo 3={q % 3}, '
          f'q modulo 5={q % 5}')


if __name__ == '__main__':
    verify_witness(498, 218166829)
    verify_witness(166, 46202197673)
    assert (1 << 83) + (1 << 42) + 1 == 997 * 46202197673 * 209957719973
    assert (1 << 166) + 1 == ((1 << 83) + (1 << 42) + 1) * ((1 << 83) - (1 << 42) + 1)
    print('Both prime/divisibility/residue checks and the independent factorization passed.')
