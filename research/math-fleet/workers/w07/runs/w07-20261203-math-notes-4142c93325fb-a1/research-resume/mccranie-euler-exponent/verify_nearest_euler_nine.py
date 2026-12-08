"""Finite certificate for e=9 and q=k+2. No third-prime primality test."""

from math import isqrt


def primes_through(limit):
    table = bytearray(b"\1") * (limit + 1)
    table[:2] = b"\0\0"
    for candidate in range(2, isqrt(limit) + 1):
        if table[candidate]:
            start = candidate * candidate
            table[start::candidate] = b"\0" * ((limit - start) // candidate + 1)
    return [q for q, prime in enumerate(table) if prime]


def floor_test(q, ell, allowed_exponents):
    k = q - 2
    p = (q - 1)**2 + ell
    P = p * p
    H = P + p + 1
    A = (q - 1) * q**9
    B = k * ((q**10 - 1) // (q - 1))
    E = A * P - B * H
    assert E > 0
    r, gap = divmod(A * P, E)
    if not gap or r <= p:
        return []
    numerator = B * H + (k - 1) * (r - 1)
    return [b for b in allowed_exponents if gap * r**b == numerator]


def auxiliary_data(q, d, j):
    B = q * (q - 2)
    w = (B + 2) * d + 3 * B + j
    v = (B + 1) * w - d
    S = v*v + v*w + w*w + 3*w + 3
    g = 3 * B - d*d - j*w
    return S, g


def verify():
    primes = primes_through(6 * 47**2 + 13)
    checks = [0, 0, 0]
    for ell in range(1, 48, 2):
        for q in primes:
            if q % 12 != 1:
                continue
            if q < 6 * ell**2 + 13:
                checks[0] += 1
                assert not floor_test(q, ell, (2,)), (q, ell)
            if ell <= 31 and q < 12 * ell**2:
                checks[1] += 1
                assert not floor_test(q, ell, range(4, 17, 2)), (q, ell)
    for d in (1, 3, 5):
        for j in (-3, -1, 1, 3):
            S0, _ = auxiliary_data(0, d, j)
            constant = abs(-2 * S0 + 3)
            assert constant % 2 == 1 and constant < primes[-1]
            for q in primes:
                if q % 12 != 1 or constant % q:
                    continue
                checks[2] += 1
                S, g = auxiliary_data(q, d, j)
                assert q**9 * g != (q - 2) * S + (q - 3) * (q - 1)
    print(f"{checks[0]} quadratic choices and {checks[1]} higher-exponent "
          f"choices for small ell, {checks[2]} prime divisors in the "
          "large-ell case. Zero solutions.")


if __name__ == "__main__":
    verify()
