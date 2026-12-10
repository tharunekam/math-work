"""Primitive factor capacities for D=6, squarefree supports. Stdlib only."""
import hashlib
import json
import math
from functools import cache
from itertools import combinations

LIMIT = 1 << 20
Q_LIMIT = 3000
sieve = bytearray(b'\1') * (LIMIT + 1)
sieve[:2] = b'\0\0'
for p in range(2, math.isqrt(LIMIT) + 1):
    if sieve[p]:
        sieve[p*p::p] = b'\0' * ((LIMIT-p*p)//p + 1)
primes = [p for p in range(5, Q_LIMIT) if sieve[p]]

@cache
def fib(n):
    if n == 0:
        return 0, 1
    a, b = fib(n//2)
    c, d = a*(2*b-a), a*a+b*b
    return (d, c+d) if n % 2 else (c, d)

def quotient(ls):
    num = den = 1
    for k in range(len(ls)+1):
        for sub in combinations(ls, k):
            a, b = fib(3*math.prod(sub))
            f = 2*b-a
            if (len(ls)-k) % 2:
                den *= f
            else:
                num *= f
    assert num % den == 0
    return num//den

def supports(i=0, ls=(), q=1):
    for k in range(i, len(primes)):
        p = primes[k]
        if q*p >= Q_LIMIT:
            break
        yield ls+(p,)
        yield from supports(k+1, ls+(p,), q*p)

rows = []
for ls in supports():
    q, v = math.prod(ls), math.prod(p-1 for p in ls)
    n = quotient(ls)
    assert n > 0
    found = []
    # All eligible primes are split and are 1 mod 2q.
    for a in range(1, (LIMIT+1)//(2*q)+1):
        for p in (2*q*a+1,):
            if p <= LIMIT and sieve[p] and n % p == 0:
                found.append(p)
                while n % p == 0:
                    n //= p
    h = len(found) + (n.bit_length()-1)//20
    rows.append([q, v, sorted(found), n.bit_length(), h])
rows.sort()
assert len(rows) == len({r[0] for r in rows}) == 910
assert 4**7 > 5**6 and 900**7 < Q_LIMIT**6
B = 8*Q_LIMIT*900//81
assert B**4*1000**81*900**54 > 1619**81*901**54
assert 1619**2-1619*1000-1000**2 > 0
bad = [r for r in rows if r[0] not in primes and 27*r[4] > 4*r[1]]
assert len(bad)==1 and bad[0][0]==35 and bad[0][4]==4
singles = [r for r in rows if r[0] in primes and 4*r[4]>r[1]]
assert [r[0] for r in singles]==[5,7] and [r[4] for r in singles]==[2,2]
print(json.dumps({"rows":len(rows), "rows_sha256":hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(), "exception":bad, "charged_singletons":singles, "cutoff":Q_LIMIT,"factor_cutoff":LIMIT,"large_base":B},sort_keys=True))
