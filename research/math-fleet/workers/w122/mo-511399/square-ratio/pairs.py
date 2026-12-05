"""Enumerate all positive x making (p^2*x+1)(q^2*x+1) square."""
from collections import Counter
from math import gcd, isqrt
import json
import sys


def smallest_factors(limit):
    table = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if table[prime] != prime:
            continue
        for index in range(prime * prime, limit + 1, prime):
            if table[index] == index:
                table[index] = prime
    return table


def square_divisors(left, right, table):
    factors = Counter()
    for value in (left, right):
        while value > 1:
            p = table[value]
            factors[p] += 2
            value //= p
    ds = [1]
    for p, exponent in factors.items():
        base = ds[:]
        for _ in range(exponent):
            base = [n*p for n in base]
            ds.extend(base)
    return ds


def pair_inputs(p, q, table):
    if not 0 < p < q or gcd(p,q) != 1:
        raise ValueError((p,q))
    P,Q=p*p,q*q
    d = Q-P
    s = d*d
    denominator = 4*P*Q
    inputs = []
    for k in square_divisors(q-p,q+p,table):
        if k >= d:
            continue
        b = s//k
        if (b-k)%(4*p*q):
            continue
        numerator = k+b-2*(P+Q)
        if numerator <= 0 or numerator%denominator:
            continue
        x = numerator//denominator
        root=(b-k)//(4*p*q)
        if root*root != (P*x+1)*(Q*x+1):
            raise AssertionError((p,q,x,root))
        inputs.append(x)
    return sorted(inputs)


def main(pmax, qmax):
    table = smallest_factors(2*qmax)
    hist = Counter()
    for p in range(1,pmax+1):
        for q in range(p+1,qmax+1):
            if gcd(p,q) != 1:
                continue
            xs = pair_inputs(p,q,table)
            hist[len(xs)]+=1
            if len(xs)>=2:
                print(json.dumps([p,q,xs],separators=(',',':')))
    print(json.dumps(dict(sorted(hist.items()))), file=sys.stderr)


if __name__ == '__main__':
    main(*map(int, sys.argv[1:]))
