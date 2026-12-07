"""Independently replay all small-prime valuations by sieving only to max(p)."""
import csv
from hashlib import sha1
from math import gcd, isqrt
from pathlib import Path

here = Path(__file__).resolve().parent
inputs = (here.parent.parent / "all-families-100m.csv").read_bytes()
assert sha1(b"blob " + str(len(inputs)).encode() + b"\0" + inputs).hexdigest() == "4b54126c1e8145c4ae98537b7be181a131533a9b"
family = [tuple(map(int, row)) for row in list(csv.reader(inputs.decode().splitlines()))[1:]]
with (here / "saturation-witnesses.csv").open() as handle:
    witness = [tuple(map(int, row)) for row in list(csv.reader(handle))[1:]]
assert sorted(x[:4] for x in witness) == sorted(family)
assert len(set(family)) == len({x[0] for x in family}) == 937
limit = max(x[4] for x in witness)
prime = bytearray(b"\1") * (limit + 1)
prime[0:2] = b"\0\0"
for i in range(2, isqrt(limit) + 1):
    if prime[i]:
        prime[i*i::i] = b"\0" * ((limit - i*i)//i + 1)
for f, c, l, h, p, b in witness:
    assert prime[p] and c == p*b and gcd(10*b, p) == 1
print(f"{len(family)} family certificates verified, largest witness {limit}")

def factor(number):
    primes = {}
    p = 2
    while p * p <= number:
        while number % p == 0:
            primes[p] = primes.get(p, 0) + 1
            number //= p
        p += 1
    if number > 1:
        primes[number] = 1
    return primes

def signature(c):
    f = factor(c)
    delta = f.pop(2, 0) - f.pop(5, 0)
    if delta:
        f[0] = delta
    return f

signatures = [signature(row[1]) for row in witness]
pairs = distinct = 0
for i, (f, c, l, h, p, b) in enumerate(witness):
    for j in range(i):
        other = witness[j]
        v = signatures[i]
        w = signatures[j]
        d = gcd(h, other[3])
        assert any(v.get(t, 0) * (other[3] // d) != w.get(t, 0) * (h // d)
                   for t in v.keys() | w.keys())
        pairs += 1
        distinct += v != w
assert (pairs, distinct) == (438516, 438515)
a, b = [row for row in witness if row[1] == 3873311]
assert gcd(a[0] - 10, b[0] - 10) == 1
d = gcd(a[3], b[3])
period = a[3] // d * b[3]
start = (a[2] + a[3] * (((b[2] - a[2]) // d) *
                         pow(a[3] // d, -1, b[3] // d))) % period
assert (start, period) == (257187555685967, 267468314676002)
print(f"{pairs} nonzero resultant checks, {distinct} independent pairs of codes")
