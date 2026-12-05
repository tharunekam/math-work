"""Replay the remaining full-field witnesses using carryless polynomial multiplication."""
import csv
from math import gcd
import sys

m = int(sys.argv[1])
modulus = (1 << m) | int(sys.argv[2], 0)
mask = (1 << m) - 1

def base_product(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x > mask:
            x ^= modulus
    return result

def absolute_trace(x):
    total = 0
    for _ in range(m):
        total ^= x
        x = base_product(x, x)
    return total

# The trace is binary-linear. The least integer of trace one is the first
# polynomial-basis vector of trace one, since every smaller integer is spanned
# by earlier basis vectors of trace zero.
eta = next(1 << i for i in range(m) if absolute_trace(1 << i) == 1)

def tower_product(x, y):
    a, b, c, d = x & mask, x >> m, y & mask, y >> m
    bd = base_product(b, d)
    return (base_product(a, c) ^ base_product(eta, bd)) | ((base_product(a, d) ^ base_product(b, c) ^ bd) << m)

def power(x, d):
    result = 1
    while d:
        if d & 1:
            result = tower_product(result, x)
        x = tower_product(x, x)
        d >>= 1
    return result

def normalize(d):
    h = mask + 2
    return min(((d << k) % mask, min((d << k) % h, -(d << k) % h)) for k in range(m))

candidates = set()
partners = {}
with open(sys.argv[3]) as source:
    for line in source:
        s, r, d, u, v = map(int, line.split())
        assert normalize(d) == (s,r)
        assert normalize(pow(d, -1, (1 << (2*m)) - 1)) == (u,v)
        candidates.add((s,r))
        partners[s,r] = (u,v)

covered = set()
with open(sys.argv[4]) as source:
    for row in csv.DictReader(source):
        if row['status'] != '6':
            continue
        s, r, d, b, x, y, z = (int(row[k]) for k in ['s','r','d','output','x0','x1','x2'])
        assert 0 < d < (1 << (2*m))-1 and gcd(d,(1 << (2*m))-1)==1
        assert (s,r) in candidates and (s,r) == normalize(d)
        assert all(0 <= value < 1 << (2*m) for value in (b,x,y,z))
        inputs = [x, x^1, y, y^1, z, z^1]
        assert len(set(inputs)) == 6
        assert all((power(t,d) ^ power(t^1,d)) == b for t in inputs)
        covered |= {(s,r), partners[s,r]}
print(f"nonstandard_candidates={len(candidates)} independently_covered={len(covered)}")
assert candidates == covered
