"""Check all published witnesses, then classify every offset for the worst finalist."""

import json
import sys
from math import prod
from sympy import factorint, isprime


def check_rep(n, a, b, c, d, x, y):
    assert min(a, b, c, d, x, y) >= 0
    assert n == (2**a * 3**b)**2 + (2**c * 5**d)**2 + x*x + y*y


def full_smooth(base, n):
    # Generate from ordinary powers of 2 and 3 or 5, then square, independently
    # of the stress test's loops over pair types and squared bases.
    z, out = 1, set()
    while z*z <= n:
        y = z
        while y*y <= n:
            out.add(y*y)
            y *= base
        z *= 2
    return out


with open(sys.argv[1]) as f:
    data = json.load(f)
witnesses = data["all_finalists_first_witness"]
assert len({r[0] for r in witnesses}) == data["finalists"] == len(witnesses)
for witness in witnesses:
    check_rep(*witness)
n = data["min_n"]
known = data["min_n_representations"]
for s, *witness in known:
    check_rep(n, *witness)
    assert s == (2**witness[0]*3**witness[1])**2 + (2**witness[2]*5**witness[3])**2
claimed = {row[0] for row in known}
assert len(claimed) == len(known) == data["min_hit_count_over_finalists"]
sums = {s+t for s in full_smooth(3, n) for t in full_smooth(5, n) if s+t <= n}
mod8 = {(i*i+j*j) % 8 for i in range(8) for j in range(8)}
counts = {"mod8": 0, "bad_prime": 0, "explicit_norm": 0}
for s in sums:
    diff = n-s
    if diff % 8 not in mod8:
        assert s not in claimed
        counts["mod8"] += 1
    elif s in claimed:
        counts["explicit_norm"] += 1
    else:
        fac = factorint(diff)
        assert prod(int(p)**int(e) for p, e in fac.items()) == diff
        p = next(p for p,e in fac.items() if p % 4 == 3 and e % 2)
        assert isprime(p)
        counts["bad_prime"] += 1
print(f"explicit witnesses verified for {len(witnesses)} distinct finalists")
print(f"n={n}, exhaustive original smooth-exponent offsets={len(sums)}, {counts}")
