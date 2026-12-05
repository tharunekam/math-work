"""Replay the integer certificates for the residual 211 and 281 exclusions."""

from math import factorial, gcd, isqrt


def prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main() -> None:
    witness = 95_110_361
    assert pow(2, 422, witness) == witness - 1
    assert witness % 3 == 2 and gcd(witness, factorial(53)) == 1
    assert prime(witness)
    print('211: 95110361 divides 2^422+1, is 2 modulo 3 and is coprime to 53!')

    assert all(prime(n) for n in [3373, 241, 11])
    assert pow(2, 562, 3373) == 3372
    assert 3373 + 1 == 2 * 7 * 241
    assert 241 + 1 == 2 * 11**2
    assert gcd(11**2, 2) == 1 and 11 != 53
    print('281: 3373 divides 2^562+1, 3374=2*7*241 and 242=2*11^2.')


if __name__ == '__main__':
    main()
