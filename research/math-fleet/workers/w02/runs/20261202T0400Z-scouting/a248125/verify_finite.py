"""Check all finite cases used in the existence proof of OEIS A248125."""

from bisect import bisect_right
from math import comb, isqrt

THRESHOLD = 396_740
LAST_SMALL_WITNESS = 101


def primes_up_to(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for factor in range(2, isqrt(limit) + 1):
        if flags[factor]:
            first = factor * factor
            count = (limit - first) // factor + 1
            flags[first::factor] = bytes(count)
    return [n for n, prime in enumerate(flags) if prime]


def main():
    primes = primes_up_to(2 * THRESHOLD)
    small = {}
    paired = 0
    for n in range(1, THRESHOLD):
        p = primes[bisect_right(primes, n)]
        q = primes[bisect_right(primes, (3 * p + 1) // 2)]
        if n < p < q <= 2 * n and 2 * (p - 1) >= q and 2 * (q - 1 - p) >= p:
            paired += 1
            continue
        value = comb(2 * n, n)
        for m in range(1, LAST_SMALL_WITNESS + 1):
            if (value + comb(2 * m, m)) % (n + m) == 0:
                small[n] = m
                break
        else:
            raise ValueError(f"No witness for n={n}")
    assert paired + len(small) == THRESHOLD - 1
    print(f"Verified every positive n < {THRESHOLD}.")
    print(f"Two-prime certificates: {paired}.")
    print("Direct integer certificates:", sorted(small.items()))


if __name__ == "__main__":
    main()
