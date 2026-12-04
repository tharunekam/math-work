"""Exact finite computations used by the proof. No determinant order cutoff."""
from fractions import Fraction
from itertools import product
import json
from math import comb, factorial, gcd

sigma = {1:(1,2), 2:(2,3), 3:(1,4), 4:(3,2)}
def inflate(xs):
    return tuple(y for x in xs for y in sigma[x])
pairs = set(sigma.values())
while True:
    larger = pairs | {(sigma[i][1], sigma[j][0]) for i,j in pairs}
    if larger == pairs:
        break
    pairs = larger
triples = sorted({v[o:o + 3] for pair in pairs
                  for v in [inflate(inflate(pair))] for o in range(4)})
assert all(gcd(gcd(x,y),z) == 1 and x*z != y*y for x,y,z in triples)

def bounded_rows(d, length):
    rows = []
    for a in product(range(1,5), repeat=d):
        edge, level = [], list(a)
        while level:
            edge.append(level[-1])
            level = [y - x for x, y in zip(level, level[1:])]
        row = list(a)
        for _ in range(length - d):
            for j in reversed(range(d-1)):
                edge[j] += edge[j+1]
            row.append(edge[0])
        if len(set(row)) > 1 and min(row) >= 1 and max(row) <= 4:
            rows.append(row)
    return rows

tables = {(d,length):bounded_rows(d,length) for d,length in [(2,4),(2,5),(3,6),(3,7),(4,8)]}
assert list(map(len,tables.values())) == [2,0,2,0,0]
def mean_norm(N,s):
    return Fraction(factorial(s)**2*comb(N+s,2*s+1), factorial(2*s)*N)
assert mean_norm(10,4) == Fraction(143,50)
for s in range(1,25):
    ratio=mean_norm(2*s+4,s+1) / mean_norm(2*s+2,s)
    assert ratio - 1 == Fraction(11*s**4+39*s**3+45*s*s+25*s+12,4*(s+2)**2*(2*s+1)*(2*s+3))
print(json.dumps({"exact_three_letter_factors": triples, "nonconstant_bounded_polynomial_samples": {
    f"degree< {d}, sample count {m}":v for (d,m),v in tables.items()},
    "minimum_squared_mean_norm_at_s4":str(mean_norm(10,4)), "gcd_and_geometric_factor_checks":"passed"},
    indent=2))
