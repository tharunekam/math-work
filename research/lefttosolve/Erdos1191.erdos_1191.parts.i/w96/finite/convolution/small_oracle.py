"""Exhaust all three-block subsets of {0,...,11} and check every radix digit."""
from collections import Counter
from itertools import combinations

width, base = 4, 16
q = base ** width
low_bits = (q-1)//(base-1)
accepted = 0
for subset in range(2**(3*width)):
    marks = [a for a in range(3*width) if (subset >> a) & 1]
    forward = [sum(base**(a%width) for a in marks if a//width == r) for r in range(3)]
    reverse = [sum(base**(width-1-a%width) for a in marks if a//width == r) for r in range(3)]
    products = {(r,s): forward[r]*reverse[s] for r in range(3) for s in range(r+1)}
    counts = Counter(b-a for a, b in combinations(marks, 2))
    histograms = []
    for j in range(3):
        packed = (sum(p//q for (r,s), p in products.items() if r-s == j)
                  + sum(p%q for (r,s), p in products.items() if r-s == j+1))
        for t in range(width):
            assert (packed//(base**t)) % base == counts[j*width+1+t]
        histograms.append(packed)
    passed = all(p & low_bits == p for p in histograms)
    assert passed == all(c == 1 for c in counts.values())
    accepted += passed
print("Checked 4,096 subsets, 49,152 histogram digits and", accepted, "Sidon sets.")
