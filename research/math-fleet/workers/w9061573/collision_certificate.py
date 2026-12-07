"""Compute exact first and second moments without enumerating an lcm period."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm

def moments(system):
    rows = list(system)
    assert all(q > 0 and 0 <= a < q for q, a in rows)
    assert len({q for q, _ in rows}) == len(rows)
    mean = sum((Q(1, q) for q, _ in rows), Q(0))
    second = mean
    for (q, a), (d, b) in combinations(rows, 2):
        g = gcd(q, d)
        if (a - b) % g == 0:
            second += Q(2 * g, q * d)
    return mean, second

def blank_bound(system):
    mean, second = moments(system)
    return 1 - mean * mean / second if second else Q(1)

def choose_balanced(moduli):
    """Minimize the sum of pairwise overlaps conditional on this residue."""
    chosen = []
    for q in moduli:
        def cost(a):
            return sum((Q(g, d) for d, b in chosen
                        if (a - b) % (g := gcd(q, d)) == 0), Q(0))
        a = min(range(q), key=cost)
        chosen.append((q, a))
    return chosen

def check_by_period(system):
    period = lcm(*(q for q, _ in system))
    assert period <= 100000
    hits = [sum(x % q == a for q, a in system) for x in range(period)]
    mean, second = moments(system)
    assert mean == Q(sum(hits), period)
    assert second == Q(sum(k*k for k in hits), period)
    assert Q(hits.count(0), period) <= blank_bound(system)
    return Q(hits.count(0), period)

if __name__ == "__main__":
    from itertools import product
    checked = 0
    for moduli in [(2, 4, 6), (3, 4, 6), (4, 6, 8), (2, 3, 5, 6), (4, 6, 9, 12)]:
        for residues in product(*(range(q) for q in moduli)):
            check_by_period(list(zip(moduli, residues)))
            checked += 1
    print("exhaustive residue systems checked:", checked)
    moduli = [6, 10, 12, 14, 18, 20, 24, 30]
    balanced = choose_balanced(moduli)
    mean, second = moments(balanced)
    variance = second - mean*mean
    assert variance <= sum((Q(1, q)*(1-Q(1, q)) for q in moduli), Q(0))
    print("balanced system:", balanced)
    print("mean:", mean, "variance:", variance)
    print("actual blank fraction:", check_by_period(balanced))
    print("certified upper bound:", blank_bound(balanced))
