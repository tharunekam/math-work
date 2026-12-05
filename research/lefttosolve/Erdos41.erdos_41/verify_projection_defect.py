"""Exhaust arbitrary subsets of small cyclic groups and verify the signed collision estimate."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
tested = triggered = 0
for modulus in range(2, 15):
    for size in range(1, modulus + 1):
        for tail in combinations(range(1, modulus), size - 1):
            points = (0,) + tail
            counts = Counter(sum(t) % modulus for t in combinations_with_replacement(points, 3))
            energy = sum(comb(v, 2) for v in counts.values())
            for q in range(1, modulus):
                if modulus % q:
                    continue
                K = modulus // q
                fibers = list(Counter(a % q for a in points).values())
                n = len(fibers)
                T = sum(t*(t-1) for t in fibers)
                labels = [t*(T-t*(t-1)//2) for t in fibers]
                assert 18*energy*K >= sum(v*v for v in labels) - K*sum(labels)
                if size >= 2*n and size**3 >= 8*K*n*n:
                    assert 576*K*n**3*energy >= size**6
                    triggered += 1
                tested += 1
print(tested, "subset/quotient cases;", triggered, "met the explicit lower-bound hypotheses")
