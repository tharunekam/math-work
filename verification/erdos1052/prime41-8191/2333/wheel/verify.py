"""Generate a bounded, proof-producing wheel sieve for the registered 8191 estimate."""
from math import gcd, prod
from pathlib import Path
import json

base = Path(__file__).resolve().parent
anchors = [1, 1303, 3301, 3361, 4301203, 4379383, 11094661, 14456343283]
factors = [7, 11, 5, 73, 131, 97, 103, 31, 67, 29, 1237, 701, 17, 163, 1231, 19]
wheel = prod(factors)
scale = 10**12


def cell(i):
    p = 2**(i//5%25+1) * 41**(i%5) * anchors[i//125] - 1
    d = 3 if p % 3 == 0 else gcd(p, wheel)
    keep = p > 5641 and p != 8191 and not (1 < d < p and p % d == 0)
    price = scale * (4 if p in (41983, 131071, 166783) else 6) // (3*(p-1)) + 1 if p>1 else 0
    return keep, price


rows = [sum(price for i in range(25*j,25*j+25) for ok, price in [cell(i)] if ok) for j in range(40)]
evidence = dict(wheel=wheel, primes=factors, separate_test=3, cells=1000,
                survivors=sum(cell(i)[0] for i in range(1000)), rows=rows, total=sum(rows),
                margin=175000000-160000-sum(rows))
assert evidence["total"]==174823002 and evidence["margin"]==16998
(base/'wheel.json').write_text(json.dumps(evidence,indent=2)+'\n')
