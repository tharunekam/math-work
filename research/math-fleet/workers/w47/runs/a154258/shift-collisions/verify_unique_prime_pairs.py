"""Check the two progressions in UniquePrimePairs.md using only Python's standard library."""
from collections import Counter
from math import gcd, isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def cycle(p):
    a, b = 0, 1
    terms = []
    while not terms or (a, b) != (0, 1):
        terms.append(a)
        a, b = b, (a + b) % p
    return terms


def duplicated(f, q, family, t):
    if family == "small":
        return t % q
    k = 1 if family == "A" else 3
    return (f[(2 * t - k) % len(f)] + f[t % len(f)] ** 2) % q


def classes(parity, period):
    for d in ((14, 22, 30) if parity else (9, 17, 59)):
        yield "small", d
    for t in range(period):
        if (t % 3 == 1) == bool(parity):
            yield "A", t
        if parity and t % 3 == 1:
            yield "B", t


def verify(r, m, primes, guard, seed):
    parity = r % 2
    assert len(set([2, guard] + primes)) == len(primes) + 2
    assert all(prime(p) for p in primes + [guard])
    assert 0 <= r < m and m == 2 * guard * prod(primes)
    cycles = {p: cycle(p) for p in primes + [guard]}
    period = lcm(3, *(len(cycles[p]) for p in primes))
    counts = Counter()
    for family, t in classes(parity, period):
        divisors = [p for p in primes if duplicated(cycles[p], p, family, t) == r % p]
        assert divisors
        counts[len(divisors)] += 1
    guard_period = lcm(3, len(cycles[guard]))
    for family, t in classes(parity, guard_period):
        rem = (r - duplicated(cycles[guard], guard, family, t)) % guard
        assert all(rem != p % guard for p in primes)
    s, t = seed
    fib = [0, 1]
    for _ in range(max(seed)):
        fib.append(fib[-1] + fib[-2])
    d = fib[s] + fib[t] ** 2
    assert min(s, t) >= 2 and (fib[s] % 2 or fib[t] % 2) and gcd(r - d, m) == 1
    k = 0
    while not prime(r + k * m - d):
        k += 1
    print(f"r={r} m={m} T={period} base_histogram={dict(sorted(counts.items()))} "
          f"guard={guard} guard_T={guard_period} seed=({s},{t}) "
          f"example_n={r+k*m} example_p={r+k*m-d}")


if __name__ == "__main__":
    verify(4217622774, 5193801690, [3, 5, 7, 11, 31, 41, 61], 29, (2, 3))
    verify(62072857311, 78265218570, [3, 5, 7, 11, 23, 31, 41, 61], 19, (2, 7))
