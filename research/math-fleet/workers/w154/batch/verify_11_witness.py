"""Verify the integer and residue calculations in the four registered v₂ cases."""

from math import gcd, isqrt


def prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main() -> None:
    assert prime(397) and prime(199)
    assert (2**22 + 1) == 397 * 10565
    assert 397 + 1 == 2 * 199
    assert gcd(199, 2) == 1 and 199 % 5 == 4
    for a in range(44):
        if a % 4 == 2 and a % 11 == 0:
            assert a % 44 == 22
    print('397 and 199 prime; 2^22+1=397*10565; 398=2*199; 199=4 modulo 5.')


if __name__ == '__main__':
    main()
