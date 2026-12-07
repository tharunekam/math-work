#!/usr/bin/env python3
"""Exact rational replay of the square fixed-point budget."""
from fractions import Fraction
import json

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
def width(n):
    return 10 ** len(str(n))
def encode_fraction(x):
    return {"numerator": x.numerator, "denominator": x.denominator}

gain = Fraction(1)
for p in PRIMES:
    gain *= max(Fraction(1), Fraction(10 * width(p), p * p))
assert gain == Fraction(10 ** 27, 402245102011858274169)
assert 23 * gain < 37 ** 5
rows = []
for q in PRIMES[1:]:
    prefix = Fraction(23, 4)
    for p in PRIMES[1:]:
        if p >= q:
            break
        prefix *= max(Fraction(1), Fraction(10 * width(p), p * p))
    row = {"prime": q, "unrestricted_ge6": encode_fraction(prefix * 10 * width(q) / q ** 6)}
    if q != 5:
        no_five = prefix / (4 if q > 5 else 1)
        bound = no_five * 10 * width(q) / q ** 6
        assert bound < 1
        row["five_absent_ge6"] = encode_fraction(bound)
    if q >= 5:
        bound = prefix * 100 * width(q) / q ** 10
        assert bound < 1
        row["five_present_ge10"] = encode_fraction(bound)
    rows.append(row)
print(json.dumps({"gain": encode_fraction(gain), "global37_margin": 37**5*402245102011858274169-23*10**27, "rows": rows}, indent=2))
