"""Optimize one nonnegative multiplier of the nine-test Gram certificate.
Read the verifier's exact functions and independently tabulate each size class.
"""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from itertools import combinations
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    verification = runpy.run_path(str(Path(__file__).with_name("verify_q3.py")))

edges = verification["edges"]
faces = verification["faces"]
edge = verification["edge"]
gram = verification["gram"]
denominator = verification["D"]
maxima = {}
for mask in range(4096):
    retained = {edge_pair for i, edge_pair in enumerate(edges) if mask & (1 << i)}
    if any(face <= retained for face in faces):
        continue
    gram_sum = 0
    for x, y in edges:
        states = []
        for axis in (1, 2, 4):
            if axis != (x ^ y):
                states.append(4 * (edge(x ^ axis, y ^ axis) in retained)
                              + 2 * (edge(x, x ^ axis) in retained)
                              + (edge(y, y ^ axis) in retained))
        gram_sum += gram(int((x, y) in retained), *states)
    k = len(retained)
    maxima[k] = max(gram_sum, maxima.get(k, gram_sum))

candidates = {Fraction(0)}
for (a, x), (b, y) in combinations(maxima.items(), 2):
    if x != y:
        crossing = Fraction((a - b) * denominator, y - x)
        if crossing >= 0:
            candidates.add(crossing)

def score(k, g, multiplier):
    return Fraction(k, 12) + multiplier * Fraction(g, 12 * denominator)

bound, multiplier = min((max(score(k, g, c) for k, g in maxima.items()), c)
                        for c in candidates)
assert (bound, multiplier) == (Fraction(9939, 16052), Fraction(4000, 4013))
print("edge count, largest unscaled Gram sum:", sorted(maxima.items()))
print("multiplier:", multiplier, "local bound:", bound)
print("equality sizes:", [k for k, g in maxima.items() if score(k, g, multiplier) == bound])
