"""Find new small odd-order multipliers at the binary level 24."""
import json
from math import gcd, prod
from sympy import factorint, isprime

old = (3, 11, 13, 17, 23, 31, 35, 43, 47, 59, 71, 73, 107, 125)
trial = prod((3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37))
for d in range(5, 256, 2):
    if any(d % forbidden == 0 for forbidden in old):
        continue
    if d <= 125 and isprime(d):
        continue
    factors = tuple(factorint(d))
    start = 1 if d > 125 else 350000 // d + 1
    limit = 16000
    for i in range(start, limit + 1):
        j = d * i
        p = 1 + (j << 25)
        if gcd(p, trial) != 1:
            continue
        if pow(53, (1 << 24) * d, p) != p - 1 or not isprime(p):
            continue
        if any(pow(53, (1 << 24) * (d // f), p) == p - 1 for f in factors):
            continue
        print(json.dumps(dict(d=d, j=j, p=p)),flush=True)
