"""Check smaller witnesses for A248125 through ten million, using exact arithmetic."""

from array import array
from math import comb, isqrt

from verify_finite import primes_up_to

LIMIT = 10_000_000
EXCEPTIONS = {364, 408}


def main():
    # A prime p certifies n if its upper base-p digit carries, its lower
    # digit lies in [1,(p-1)/2], and n < p². Each prime's intervals are disjoint.
    diff = array("i", [0]) * (LIMIT + 2)
    for p in primes_up_to(isqrt(2 * LIMIT)):
        for t in range((p + 1) // 2, p):
            lo = t * p + 1
            if lo > LIMIT:
                break
            hi = min(t * p + (p - 1) // 2, LIMIT)
            if lo <= hi:
                diff[lo] += 1
                diff[hi + 1] -= 1

    missed = []
    count = 0
    for n in range(1, LIMIT + 1):
        count += diff[n]
        if n >= 67 and count < 2:
            missed.append(n)
    print(f"Cases without two-prime certificates: {len(missed)}, largest {max(missed)}.")
    print(f"Two-prime certificates for every n from {1 + max(missed)} through {LIMIT}.")

    # At n with fewer than two certifying primes, check exact binomial residues.
    for n in missed:
        bn = comb(2 * n, n)
        bm = 1
        for m in range(1, n):
            bm = bm * (4 * m - 2) // m
            if (bn + bm) % (n + m) == 0:
                if n in EXCEPTIONS:
                    raise AssertionError(f"Unexpected smaller witness for n={n}: m={m}")
                break
        else:
            if n not in EXCEPTIONS:
                raise AssertionError(f"No smaller witness for n={n}")
    assert EXCEPTIONS.issubset(missed)
    print(f"Strict witnesses verified for 67 <= n <= {LIMIT} except {sorted(EXCEPTIONS)}.")
    print("Those two exceptions were checked against every 1 <= m < n.")


if __name__ == "__main__":
    main()
