"""Verify complete coverage of all unit residues and each six-point subfield certificate."""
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
powers, logarithms = [], {}
for i in range(order):
    assert z and z not in logarithms
    logarithms[z] = i
    powers.append(z)
    z = multiply(z, 2)
assert z == 1

def power(x,d):
    return powers[logarithms[x] * d % order] if x else 0

seen, rejected, retained = set(), 0, 0
with open(sys.argv[3]) as source:
    for row in csv.DictReader(source):
        d = int(row['d'])
        orb = {(d << k) % order for k in range(m)}
        assert math.gcd(d,order) == 1 and min(orb) == d
        assert len(orb) == int(row['orbit_size']) and seen.isdisjoint(orb)
        seen.update(orb)
        verdict = int(row['uniformity_or_lower_bound'])
        if verdict == 6:
            b,x,y,z = (int(row[k]) for k in ['output','x0','x1','x2'])
            roots = [x,x^1,y,y^1,z,z^1]
            assert len(set(roots)) == 6
            assert all(power(t,d)^power(t^1,d) == b for t in roots)
            rejected += 1
        else:
            freq = {}
            for x in range(0,q,2):
                b = power(x,d)^power(x^1,d)
                freq[b] = freq.get(b,0)+2
            assert max(freq.values()) == verdict
            retained += 1

assert seen == {d for d in range(1,order) if math.gcd(d,order)==1}
print(f"covered_units={len(seen)} verified_rejections={rejected} exact_survivors={retained}")
