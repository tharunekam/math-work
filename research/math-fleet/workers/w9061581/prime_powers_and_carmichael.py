"""Check the arithmetic in the A226014 prime-power and Carmichael exclusions."""

from fractions import Fraction
from math import gcd, isqrt, lcm, prod


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def order2(n, multiple):
    assert pow(2, multiple, n) == 1
    order = multiple
    for p in factors(multiple):
        while order % p == 0 and pow(2, order // p, n) == 1:
            order //= p
    return order


def odd_count(n, d):
    r = 1
    c = 0
    for _ in range(d):
        c += r % 2
        r = 2 * r % n
    assert r == 1
    return c


def power_of_two(n):
    return n > 0 and n & (n - 1) == 0


def check_prime_powers():
    for p in (3, 487, 56598313):
        assert factors(p) == {p: 1}
        n = p * p
        assert pow(10, p - 1, n) == 1
        cube_residue = pow(10, p - 1, n * p)
        assert cube_residue != 1
        d = order2(p, p - 1)
        c = odd_count(p, d)
        assert pow(2, d, n) != 1
        assert order2(n, p * (p - 1)) == p * d
        square_count = ((p - 1) // 2) * d + c
        assert (n - 1) % square_count != 0
        assert not power_of_two(n + 1)
        print("prime power:", p, d, c, square_count, (n - 1) % square_count, cube_residue)


def check_carmichael():
    for n, primes in (
        (7816642561, (7, 13, 5581, 15391)),
        (49413980161, (7, 13, 4231, 128341)),
        (32713826587115521, (23, 89, 2381, 15137, 443419)),
    ):
        assert n == prod(primes)
        assert len(set(primes)) == len(primes) and all(factors(p) == {p: 1} for p in primes)
        lam = lcm(*(p - 1 for p in primes))
        d = order2(n, lam)
        assert (n - 1) % lam == 0 and power_of_two((n - 1) // lam)
        assert pow(10, n - 1, n) == 1 and not power_of_two(n + 1)
        if n != 32713826587115521:
            c = odd_count(n, d)
            assert (n - 1) % c != 0
            print("Carmichael:", n, lam, d, c, (n - 1) % c)
            continue
        assert d == 199669351728
        assert isqrt(n) < 181000000 and n < 2**55
        assert min(primes) > 16 and min(primes[1:]) > 81
        assert Fraction(5, 4) * Fraction(10, 9)**4 < 2
        bound = 181000000 * 56 * 2
        center = Fraction(d * (n - 1), 2 * n)
        odd = (n - 1) // ((n - 1) & (1 - n))
        assert odd == 62396672415
        assert odd + bound < center < 2 * odd - bound
        print("Carmichael interval:", n, lam, d, odd, 2 * odd, bound)


if __name__ == "__main__":
    check_prime_powers()
    check_carmichael()
