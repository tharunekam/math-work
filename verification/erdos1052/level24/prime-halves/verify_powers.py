"""Exact arithmetic for the level-24 half-chain obstruction. Standard library only."""

from math import gcd, isqrt, prod

K = 24
MULTIPLIERS = (1, 5, 7, 35)
# For each example, r, C_d modulo 11, and the odd part of q-1 factored.
EXAMPLES = {
    1: (6_399_406_801, 5, {3: 2, 5: 1, 31: 2, 109: 1, 1277: 1}),
    5: (4_380_471_276_241, 9, {3: 1, 5: 1, 59: 1, 71: 1, 2617: 1, 25057: 1}),
    7: (4_145_674_138_321, 6, {3: 1, 5: 2, 7: 1, 13: 1, 107: 1, 199: 1, 26833: 1}),
    35: (4_134_482_641, 2, {3: 2, 5: 1, 7: 1, 2083: 1, 5927: 1}),
}


def trial_prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % k for k in range(3, isqrt(n) + 1, 2)))


def lucas_prime(n, factors):
    assert n - 1 == prod(p**e for p, e in factors.items())
    assert all(trial_prime(p) for p in factors)
    for witness in range(2, 200):
        if pow(witness, n - 1, n) == 1 and all(
            gcd(pow(witness, (n - 1) // p, n) - 1, n) == 1 for p in factors
        ):
            return witness
    raise AssertionError(f"missing Lucas witness for {n}")


def resultant(j, d):
    a, b = 2**j, 2**j - 1
    exponent = 2**(j + 2) * d
    modulus = a**exponent - b**exponent
    assert gcd(modulus, pow(53, 2**K * d, modulus) + 1) == 1

    # Independent difference-of-squares factorization and repeated squaring.
    x, y = a**d, b**d
    factors = [x - y]
    for _ in range(j + 2):
        factors.append(x + y)
        x *= x
        y *= y
    assert modulus == prod(factors)
    for factor in factors:
        residue = 53**d % factor
        for _ in range(K):
            residue = residue * residue % factor
        assert gcd(factor, residue + 1) == 1
    return 1


def cyclotomic_mod_11(d):
    x = pow(53, 2**K, 11)
    if d == 1:
        return (x + 1) * pow(2, -1, 11) % 11
    if d in (5, 7):
        return sum((-x)**i for i in range(d)) % 11
    assert d == 35
    # Phi_70(x) = Phi_10(x^7) / Phi_10(x).
    return sum((-x**7)**i for i in range(5)) * pow(
        sum((-x)**i for i in range(5)), -1, 11
    ) % 11


def examples():
    # The exact sectors Phi_10(X), Phi_70(X) divide X^5+1, X^35+1.
    x5 = pow(53, 2**K, 5)
    x7 = pow(53, 2**K, 7)
    assert x5 == 1 and all((pow(x5, d, 5) + 1) % 5 == 2 for d in (5, 35))
    assert x7 == 4 and (pow(x7, 35, 7) + 1) % 7 == 3
    signs = tuple(1 if pow((1 - 2**j) % 53, 26, 53) == 1 else -1
                  for j in range(1, 10))
    assert signs == (1, -1, 1, 1, -1, 1, -1, 1, -1)
    print("Legendre signs at depths 1..9", signs)
    for d, (r, sector, odd_part) in EXAMPLES.items():
        h = 2 * 53**4 * r - 1
        q = 2 * h - 1
        assert trial_prime(r)
        g = lucas_prime(q, {2: 25, **odd_part})
        gh = lucas_prime(h, {2: 24, **odd_part})
        assert q % 11 == sector == cyclotomic_mod_11(d)
        assert all(p % 15 == 1 for p in (r, h, q))
        assert (q - 1) % (2**25 * d) == 0
        assert (q - 1) % 2**26 == 2**25
        assert pow(53, (q - 1) // 2, q) == q - 1
        assert pow(53, 2**K * d, q) != q - 1
        m = next(j for j in range(1, 10) if (1 - 2**j) % 11 == sector)
        assert 2 < m
        print(f"d={d}: r={r}, h1={h}, q={q}, Lucas bases={g},{gh}, mod-11 depth={m}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This verification uses asserts. Run Python without -O.")
    for j in range(1, 10):
        print("depth", j, "gcds", *(resultant(j, d) for d in MULTIPLIERS), flush=True)
    examples()
