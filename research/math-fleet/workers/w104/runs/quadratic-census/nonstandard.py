"""Separate the known even-dimensional DU=4 power orbits from slice survivors."""
import math
import sys

m = int(sys.argv[1])
q = 1 << m
M = q*q - 1

def normalized(d):
    s, r = d % (q-1), d % (q+1)
    return min(((s << j) % (q-1), min((r << j) % (q+1), -(r << j) % (q+1))) for j in range(m))

known = {normalized(M - 1)}
if m < 6:
    raise ValueError("known families are enumerated here for degree at least twelve")
if m % 2:
    for j in range(1, m):
        if math.gcd(j, 2*m) == 2:
            for d in [(1 << j) + 1, (1 << (2*j)) - (1 << j) + 1]:
                known.add(normalized(d))
                known.add(normalized(pow(d, -1, M)))
elif m % 4 == 2:
    k = m // 2
    d = (1 << (2*k)) + (1 << k) + 1
    known.add(normalized(d))
    known.add(normalized(pow(d, -1, M)))

survivors = set()
with open(sys.argv[2]) as source:
    for line in source:
        if ',survives,' in line:
            s, r = map(int, line.split(',')[:2])
            survivors.add((s, r))
assert known <= survivors, sorted(known - survivors)
nonstandard = survivors - known
for s, r in sorted(nonstandard):
    d = s + (q-1) * (((r-s) * pow(q-1, -1, q+1)) % (q+1))
    print(s, r, d, *normalized(pow(d, -1, M)))
print(f'm={m} known={len(known)} unclassified={len(nonstandard)}', file=sys.stderr)
