"""Exact audit for the finite B3 residue-palette product sieve."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import prod


def is_b3(row):
    sums = [sum(t) for t in combinations_with_replacement(row, 3)]
    return len(sums) == len(set(sums))


def check(row, moduli):
    m = len(row)
    diameter = max(row) - min(row)
    modulus = prod(moduli)
    histogram = Counter((a + b) % modulus for a in row for b in row)
    fourth = Fraction(modulus * sum(c*c for c in histogram.values()), m**4)
    product_lower = Fraction(1)
    marginal_lower = Fraction(1)
    for q in moduli:
        counts = Counter(a % q for a in row)
        deficit = Fraction(q, len(counts)) - 1
        product_lower *= 1 + deficit**2 / (q-1)
        excess = Fraction(q * sum(c*c for c in counts.values()), m*m) - 1
        marginal_lower += excess**2 / (q-1)
    upper = Fraction(24*diameter, m**3) + Fraction(2*modulus,m**2)
    upper_primitive = Fraction(8*diameter, m**3) + Fraction(4*modulus,m)
    assert max(product_lower,marginal_lower) <= fourth <= min(upper, upper_primitive)
    return 1


def main():
    families = [(), (2,), (3,4), (2,3,5), (4,5,7), (5,7,9), (3,7,11), (5,11,13)]
    rows = [s for k in range(1,7) for s in combinations(range(14),k) if is_b3(s)]
    known = [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]
    assert is_b3(known)
    rows += [tuple(known[:k]) for k in range(7,21)]
    rows += [tuple(known[i::3]) for i in range(3)]
    checks = 0
    for row in rows:
        pair_sums = Counter(a+b for a in row for b in row)
        diff = Counter()
        for u,nu in pair_sums.items():
            for v,nv in pair_sums.items():
                diff[u-v] += nu*nv
        m = len(row)
        assert diff[0] == 2*m*m-m
        assert all(count <= 6*m for d,count in diff.items() if d)
        for qs in families:
            checks += check(row,qs)
    print(f"{len(rows)} ordinary B3 rows and {checks} exact CRT inequalities passed")


if __name__ == "__main__":
    main()
