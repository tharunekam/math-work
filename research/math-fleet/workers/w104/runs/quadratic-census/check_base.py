"""Verify complete coverage of all unit residues and each six-point subfield certificate."""
from array import array
import csv
import math
import sys

m, low = int(sys.argv[1]), int(sys.argv[2], 0)
q = 1 << m
modulus = q | low
order = q - 1

def multiply(x, y):
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        if x & q:
            x ^= modulus
        y >>= 1
    return v

# Independent complete certification of the multiplicative generator followed
# by evaluation via integer residues. The field model is F2[X]/(modulus).
z = 1
powers = array("I", [0]) * order
logarithms = array("I", [q]) * q
for i in range(order):
    assert 0 < z < q and logarithms[z] == q
    logarithms[z] = i
    powers[i] = z
    z = multiply(z, 2)
assert z == 1

def power(x,d):
    return powers[logarithms[x] * d % order] if x else 0

seen = bytearray(order)
rejected, retained = 0, 0
with open(sys.argv[3]) as source:
    for row in csv.DictReader(source):
        d = int(row['d'])
        orb = {(d << k) % order for k in range(m)}
        assert math.gcd(d,order) == 1 and min(orb) == d
        assert len(orb) == int(row['orbit_size'])
        for residue in orb:
            assert not seen[residue]
            seen[residue] = 1
        verdict = int(row['uniformity_or_lower_bound'])
        if verdict == 6:
            b,x,y,z = (int(row[k]) for k in ['output','x0','x1','x2'])
            roots = [x,x^1,y,y^1,z,z^1]
            assert len(set(roots)) == 6 and all(0 <= t < q for t in roots)
            assert all(power(t,d)^power(t^1,d) == b for t in roots)
            rejected += 1
        else:
            assert verdict in (2, 4)
            freq = bytearray(q)
            for x in range(0,q,2):
                b = power(x,d)^power(x^1,d)
                freq[b] += 2
                assert freq[b] <= verdict
            assert max(freq) == verdict
            retained += 1

assert all(bool(marked) == (math.gcd(d,order)==1) for d, marked in enumerate(seen))
print(f"covered_units={sum(seen)} verified_rejections={rejected} exact_survivors={retained}")
