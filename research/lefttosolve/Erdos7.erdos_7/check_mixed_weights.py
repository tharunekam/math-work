"""Exact order statistics for the weights of distinct odd mixed moduli."""
from collections import Counter
from fractions import Fraction


def weight_denominator(n):
    distinct = 0
    denominator = 1
    p = 3
    while p * p <= n:
        if n % p == 0:
            distinct += 1
            while n % p == 0:
                denominator *= p - 1
                n //= p
        p += 2
    if n > 1:
        distinct += 1
        denominator *= n - 1
    return distinct, denominator


def heaviest():
    # For each odd prime p, p <= (p-1)^2. Thus B(m) <= 96 implies m <= 9216.
    candidates = []
    for m in range(3, 96**2 + 1, 2):
        distinct, denominator = weight_denominator(m)
        assert m <= denominator**2
        if distinct >= 2 and denominator <= 96:
            candidates.append((denominator, m))
    return sorted(candidates)


if __name__ == "__main__":
    rows = heaviest()
    counts = Counter(d for d, _ in rows)
    assert len(rows) == 43 and counts[96] == 6
    upper_bound = sum(Fraction(1, d) for d, _ in rows[:38])
    assert upper_bound == Fraction(79693, 79695)
    print("Denominator frequencies:", sorted(counts.items()))
    print("Maximum total weight for 38 distinct mixed moduli:", upper_bound)
    print("Strict deficit:", 1 - upper_bound)
