"""Replay every diagnostic and compare the 78 exponents to standard Frobenius orbits."""
import csv
import math
from pathlib import Path


def multiply(x, y, size, poly):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & size:
            x ^= poly
    return z


def power(x, e, size, poly):
    y = 1
    while e:
        if e & 1:
            y = multiply(x, y, size, poly)
        x = multiply(x, x, size, poly)
        e >>= 1
    return y


def standard_orbits(m):
    n = 2*m
    mod = (1 << n) - 1
    bases = {mod-1}
    if m % 2:
        for j in range(1, n):
            if math.gcd(j, n) == 2:
                bases.update(((1 << j)+1, (1 << (2*j))-(1 << j)+1))
    elif m % 4 == 2:
        k = m//2
        bases.add((1 << (2*k))+(1 << k)+1)
    inv = {pow(d, -1, mod) for d in bases}
    return {(d << i) % mod for d in bases | inv for i in range(n)}


source = Path(__file__).with_name("antipodal-census.csv")
rows = list(csv.DictReader(source.open()))
assert len(rows) == 78
assert {(int(r["m"]),int(r["k"])) for r in rows} == {(m,k) for m in range(1,13) for k in range(m)}
for row in rows:
    m,k,d,perm,delta,poly,y = [int(row[c]) for c in ("m","k","exponent","permutation","uniformity","polynomial","output")]
    size = 1 << (2*m)
    assert d == 1+(1 << k)*((1 << m)+1)
    assert perm == (math.gcd(d,size-1)==1)
    data = [int(row[c]) for c in ("x0","x1","x2") if row[c]]
    assert len(data) == min(3,delta//2) and len(set(data)) == len(data)
    assert all(x%2==0 and 0<=x<size for x in data)
    assert all(power(x,d,size,poly)^power(x+1,d,size,poly)==y for x in data)
    if m >= 4:
        assert (perm and delta==4) == ((k==0 and m%2==1) or (2*k==m and m%4==2))
    if m >= 2:
        assert (perm and delta==4) == ((d % (size-1)) in standard_orbits(m))
    print(f"{m},{k},{delta}" if perm and delta==4 else "", end=" " if perm and delta==4 else "")
print("\nall 78 maximal-fiber diagnostics and standard-orbit comparisons passed")
