"""Primitive factor capacities for D=12, squarefree supports. Stdlib only."""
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
            f = fib(6*math.prod(sub))[0]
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
    # Every eligible prime except p=5 is +/-1 mod 2q.
    for a in range(1, (LIMIT+1)//(2*q)+1):
        for p in (2*q*a-1, 2*q*a+1):
            if p <= LIMIT and sieve[p] and n % p == 0:
                found.append(p)
                while n % p == 0:
                    n //= p
    if q == 5:
        assert n % 5 == 0
        found.append(5)
        while n % 5 == 0:
            n //= 5
    if q == 65:
        for p in (37928281, 14736206161):
            assert p > LIMIT and p % (2*q) in (1,2*q-1)
            assert all(p % d for d in range(2,math.isqrt(p)+1))
            assert n % p == 0
            found.append(p)
            while n % p == 0:
                n //= p
    h = len(found) + (n.bit_length()-1)//20
    rows.append([q, v, sorted(found), n.bit_length(), h])
rows.sort()
assert len(rows) == len({r[0] for r in rows}) == 910
assert 4**7 > 5**6 and 900**7 < Q_LIMIT**6
assert 225000*1000**24*900**8 > 1619**24*901**8
assert 1619**2-1619*1000-1000**2 > 0
assert 5*7*11*13 >= Q_LIMIT
exception = [r for r in rows if 4*r[4] > r[1]]
assert [r[0] for r in exception] == [5,7,11,13,17,19,23,29]
assert all(2*r[4] < r[1] for r in exception if r[0] not in (5,7))
assert next(r for r in rows if r[0] == 5)[4] == 4
assert next(r for r in rows if r[0] == 7)[4] == 4
# Equality at nonsingletons is relevant to triangles containing the charged 5-group.
assert all(r[0] == 35 for r in rows if 5*7 <= r[0] and r[0] not in primes and 4*r[4] == r[1])
print(json.dumps({"rows":len(rows), "rows_sha256":hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(), "exceptions":exception, "quarter_equal":[r[0] for r in rows if 4*r[4]==r[1]], "cutoff":Q_LIMIT,"factor_cutoff":LIMIT},sort_keys=True))
