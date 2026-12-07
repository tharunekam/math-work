"""Test A226014 on Jacobsen's Feitsma--Galway base-2 pseudoprime table.

Usage: python3 base_two_table.py psps.txt
Data from https://ntheory.org/data/psps.txt. A failed upper bound on the
order can only reject the first alternative. The Mersenne alternative is
tested separately for every input satisfying the decimal hypothesis.
"""
import collections
from fractions import Fraction
import hashlib
from math import gcd, isqrt
from pathlib import Path
import sys

PRIMES = tuple(x for x in range(2, 501)
               if all(x % a for a in range(2, isqrt(x) + 1)))

def prime(n):
    """Deterministic Miller--Rabin for inputs less than 2^64."""
    if n < 2 or n % 2 == 0:
        return n == 2
    odd = (n - 1) // ((n - 1) & -(n - 1))
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        y = pow(a, odd, n)
        if y in (1, n - 1):
            continue
        for _ in range((n-1).bit_length() - odd.bit_length() - 1):
            y = y*y % n
            if y == n - 1:
                break
        else:
            return False
    return True

def factors(n):
    result = []
    for p in PRIMES:
        while n % p == 0:
            result.append(p)
            n //= p
        if p*p > n:
            break
    def split(k):
        if k == 1:
            return
        if prime(k):
            result.append(k)
            return
        for c in range(1, k):
            a = b = 2
            g = 1
            while g == 1:
                a = (a*a+c)%k
                b = (b*b+c)%k
                b = (b*b+c)%k
                g = gcd(a-b, k)
            if g != k:
                split(g)
                split(k//g)
                return
        raise ArithmeticError(k)
    split(n)
    return sorted(result)

def narrow(n, exponent, oddpart):
    for p in PRIMES:
        while exponent % p == 0 and pow(2, exponent//p, n) == 1:
            exponent //= p
        if exponent <= oddpart:
            return exponent, False
    for p in set(factors(exponent)):
        while exponent % p == 0 and pow(2, exponent//p, n) == 1:
            exponent //= p
        if exponent <= oddpart:
            return exponent, False
    return exponent, True

def possible_counts(n, d, oddpart):
    """The exact Fourier bound from prime_powers_and_carmichael.md."""
    weight = Fraction(1)
    for p, e in collections.Counter(factors(n)).items():
        t = isqrt(p)
        weight *= Fraction(e+1) if t == 1 else Fraction(t, t-1)
    radius = (isqrt(n)+1) * (1+n.bit_length()) * weight
    bound = 2*n*radius
    c = oddpart
    center = d*(n-1)
    while c < d:
        if abs(2*n*c-center) <= bound:
            yield c
        c *= 2

def exact_count(n, d):
    """Odd residues are the bits of the length-d binary period of 1/n."""
    y = 1
    ones = 0
    remaining = d
    while remaining:
        width = min(remaining, 65536)
        word, y = divmod(y << width, n)
        ones += word.bit_count()
        remaining -= width
    assert y == 1
    return ones

def run(path):
    counts = collections.Counter()
    long_orbits = []
    hits = []
    last = 0
    with open(path) as rows:
        for line in rows:
            n = int(line.strip())
            assert last < n < 10**15 and n%2 and pow(2,n-1,n)==1
            last = n
            counts["table"] += 1
            if pow(10,n-1,n) != 1:
                continue
            counts["decimal"] += 1
            if (n+1) & n == 0:
                hits.append((n,"Mersenne"))
            s = (n-1)//((n-1)&-(n-1))
            if pow(2,s,n)==1:
                counts["order_le_oddpart"] += 1
                continue
            d, exact = narrow(n,n-1,s)
            if not exact:
                counts["order_le_oddpart"] += 1
                continue
            if d%2==0 and pow(2,d//2,n)==n-1:
                counts["paired"] += 1
                c=d//2
            else:
                options=list(possible_counts(n,d,s))
                if not options:
                    counts["fourier"] += 1
                    continue
                c=exact_count(n,d)
                if d>100000000:
                    long_orbits.append((n,d,c,options))
                counts["exact_unpaired"]+=1
            q,r=divmod(n-1,c)
            if r==0 and q>=2 and q&(q-1)==0:
                hits.append((n,d,c,q))
    assert counts["table"] == 1801533
    print("source_sha256",hashlib.sha256(Path(path).read_bytes()).hexdigest())
    assert counts["decimal"] == sum(counts[k] for k in ("order_le_oddpart","paired","fourier","exact_unpaired"))
    print("last",last,"counts",dict(sorted(counts.items())))
    print("hits",hits)
    print("exact_large_orbits",long_orbits)
    print("unresolved",0)

if __name__=="__main__":
    run(sys.argv[1])
