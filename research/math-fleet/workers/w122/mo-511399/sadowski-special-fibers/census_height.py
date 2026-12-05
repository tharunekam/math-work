"""Validate uniform height assumptions and project positive inputs in the 381-curve census."""
import argparse
import gzip
import json
import math
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from sympy import factorint, primerange

HERE = Path(__file__).resolve().parent

def finite_order(roots, p):
    r = [x % p for x in roots]
    if len(set(r)) != 3:
        return None
    squares = {y*y % p for y in range(p)}
    total = 1
    for x in range(p):
        value = math.prod(x + y for y in r) % p
        total += 1 if value == 0 else 2 if value in squares else 0
    return total

def torsion_bound(roots):
    orders = []
    for prime in primerange(5, 200):
        order = finite_order(roots, prime)
        if order is None:
            continue
        for other, previous in orders:
            if previous % prime and order % other and math.gcd(previous,order) <= 100:
                return [[int(other),previous],[int(prime),order]]
        orders.append((prime,order))
    raise ValueError("No small cross-prime torsion bound")

def verified_model(row, max_rank=6, szpiro_limit=5, point_digits=22, duplication_digits=40):
    a,b,c = row["abc"]
    rank = row["rank"]
    assert 0 < a < b < c < 4*10**7 and 1 <= rank <= max_rank
    roots = [a*b,a*c,b*c]
    h,j,k = roots
    disc = 16*((h-j)*(j-k)*(h-k))**2
    factors = factorint(disc)
    assert max(factors) < 10**7 and math.prod(p**e for p,e in factors.items()) == disc
    for p in factors:
        assert all(p % d for d in range(2,math.isqrt(p)+1))
    minimal_floor = math.prod(p**(e%12) for p,e in factors.items())
    conductor_floor = math.prod(p for p,e in factors.items() if e%12)
    assert minimal_floor >= 3 and disc < conductor_floor**szpiro_limit
    d,e,f = sum(roots), h*j+j*k+k*h, h*j*k
    C = max(1+2*e+8*f+abs(e*e-4*d*f), 4*(1+d+e+f))
    assert C < 10**duplication_digits
    points = row["reduced"]
    assert len(points) == rank
    for pair in points:
        x,y = map(Fraction,pair)
        assert max(abs(x.numerator),x.denominator) < 10**point_digits
        assert y*y == math.prod(x+u for u in roots)
    short_disc = 9**6 * (disc//16)
    short_a = 81*e-27*d*d
    log_bound = lambda z: 3*len(str(z))
    c1 = 11*(math.isqrt(short_disc)+1)*(8+log_bound(short_disc))**4
    c2 = 10**4*max(16*short_a**2,256*short_disc)
    assert 5*10**64*c1*log_bound(c1)*(c1+log_bound(c2)) < 10**200
    return dict(abc=row["abc"],rank=rank,points=points,
                good_primes=torsion_bound(roots),delta_factors=sorted(factors.items()))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args=parser.parse_args()
    with ZipFile(args.archive) as source:
        rows=[verified_model(json.loads(line)) for line in source.open("basis-and-search.jsonl")]
    assert len(rows) == len({tuple(row["abc"]) for row in rows}) == 381
    rows.sort(key=lambda r:(r["abc"] not in [[1,84,10333],[5,24,3749]],r["abc"]))
    args.output.write_text(json.dumps(rows,separators=(",",":")) + "\n")

if __name__ == "__main__":
    main()
