"""Check all finite comparisons in BinaryRamseyRank.md. Uses Python's standard library."""

from fractions import Fraction
from math import comb, factorial


def spread_size(m):
    return 1 if m == 0 else 2**m + 1


def order_cap(k, r):
    if r == 0:
        return k - 1
    if r % 2:
        return (2*k - 3) * spread_size((r - 1)//2)
    alternating = (k - 1) * spread_size(r//2)
    nonalternating = (3*k - 5) * spread_size((r - 2)//2)
    return max(alternating, nonalternating)


def excludes_rank(k, r):
    n = order_cap(k, r) + 1
    pairs = comb(k, 2)
    degree = pairs * comb(n - 2, k - 2)
    limit = 1_000_000 * 2**pairs
    if 2_718_282 * (degree + 1) <= limit:
        return True
    if 2_718_281 * (degree + 1) > limit:
        return False
    raise ArithmeticError(f"Undecided comparison at k={k}, r={r}")


def check():
    partial = sum(Fraction(1, factorial(j)) for j in range(13))
    assert Fraction(2_718_281, 1_000_000) < partial
    assert partial + Fraction(14, 13*factorial(13)) < Fraction(2_718_282, 1_000_000)
    # Exact small Ramsey values or lower bounds, Tables Ia and IIc in DS1.18.
    # The last entry is R(24) >= R(23).
    ramsey_lower = [6, 18, 43, 102, 205, 282, 565, 798, 1597, 1640, 2557,
                    2989, 5485, 5605, 8917, 11005, 17885, 21725, 30925,
                    39109, 49421, 49421]
    for k, lower in enumerate(ramsey_lower, start=3):
        assert order_cap(k, k - 3) < lower - 1, k
    odd = {k: excludes_rank(k, k - 4) for k in range(5, 512, 2)}
    even = {k: excludes_rank(k, k - 3) for k in range(6, 512, 2)}
    middle = {k: excludes_rank(k, k - 4) for k in range(26, 178, 2)}
    assert max(k for k in odd if not odd[k]) == 11
    assert max(k for k in even if not even[k]) == 176
    assert all(middle.values())
    assert (2_718_282 * 100)**2 < 8 * (97 * 1_000_000)**2
    assert 2*510 <= 2**255
    assert 24 * comb(512, 2) * 97**512 < 100**512
    assert 97*513 < 100*511
    print(f"Passed {len(odd) + len(even) + len(middle)} local-lemma comparisons.")
    print(f"Passed {len(ramsey_lower)} published-bound comparisons and the analytic tail.")


if __name__ == "__main__":
    check()
