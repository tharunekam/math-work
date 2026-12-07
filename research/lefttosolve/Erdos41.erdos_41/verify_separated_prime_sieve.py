"""Exact finite stress tests for the two rational losses in (1)."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd

def b3(row):
    triples = list(combinations_with_replacement(row, 3))
    return len({sum(triple) for triple in triples}) == len(triples)

def losses(row, q):
    n = len(row)
    best = 0
    for u in range(1, q):
        if gcd(u, q) != 1:
            continue
        histogram = Counter(u*a % q for a in row)
        # The signed cyclic interval error is the range of cumulative errors.
        current = low = high = 0
        for r in range(q):
            current += q * histogram[r] - n
            low, high = min(low, current), max(high, current)
        assert current == 0
        best = max(best, high-low)
    s = len({a % q for a in row})
    delta = Fraction(best, n*q)
    return max(delta**6 / 3888, (Fraction(q, s)-1)**3/(q-1)**2)

def check(row):
    n = len(row)
    energy = sum(c*c for c in Counter(a+b+c for a in row for b in row for c in row).values())
    assert energy == 6*n**3-9*n**2+4*n
    for qs in ((2, 3, 5, 7, 11, 13), (4, 9, 25), (8, 15, 7)):
        total = sum(losses(row, q) for q in qs)
        # π<22/7. Compute the slightly weaker rational bound exactly.
        upper = (max(qs)**2 + Fraction(132, 7)*(row[-1]-row[0]))*energy/n**6
        assert total <= upper

if __name__ == '__main__':
    count = 0
    for k in range(1, 6):
        for tail in combinations(range(1, 17), k-1):
            row = (0,) + tail
            if b3(row):
                check(row)
                count += 1
    large = (0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826)
    assert b3(large)
    check(large)
    print(f'{count+1} ordinary B3 rows, {3*(count+1)} exact rational sieve checks passed')
