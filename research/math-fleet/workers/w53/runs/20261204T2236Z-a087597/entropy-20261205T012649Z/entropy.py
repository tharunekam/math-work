from math import gcd, lcm

LIMIT = 56598313
SEEDS = {3, 487, 56598313}  # independently verify with wieferich.cpp

def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def vp(n, p):
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e

def local(p):
    o = p-1
    for r in factors(o):
        while o % r == 0 and pow(10, o//r, p) == 1:
            o //= r
    e = 1
    while pow(10, o, p**(e+1)) == 1:
        e += 1
    return o, e

P = set(SEEDS)
while True:
    Q = P | {r for p in P for r in factors(local(p)[0]) if r not in (2, 5)}
    if Q == P:
        break
    P = Q
primes = sorted(P, reverse=True)
info = {p: local(p) for p in primes}
rows = []
def visit(i, q, H):
    if i == len(primes):
        if q > 1 and H % 2 == 0:
            assert pow(10, H, q*q) == 1
            for r in factors(H):
                assert pow(10, H//r, q*q) != 1
            rows.append((q, H))
        return
    p = primes[i]
    o, e = info[p]
    for k in range((e+vp(H,p))//2+1):
        visit(i+1, q*p**k, lcm(H,o) if k else H)
visit(0, 1, 1)

def walk_count(t):
    a = [1]*10
    for _ in range(t-1):
        a = [(a[i-1] if i else 0)+(a[i+1] if i<9 else 0) for i in range(10)]
    return sum(a)

def prefixes(t):
    def extend(v, last, left):
        if left == 0:
            yield v
        else:
            for d in (last-1, last+1):
                if 0 <= d <= 9:
                    yield from extend(10*v+d, d, left-1)
    for first in range(10):
        yield from extend(first, first, t-1)

def check(q, H, t):
    D = q*q
    scale = 10**t
    total = primitive = accepted = 0
    for w in prefixes(t):
        lo = max(1, (w*D+scale-1)//scale)
        hi = min(D, ((w+1)*D+scale-1)//scale)
        for R in range(lo, hi):
            total += 1
            if gcd(R,D) != 1:
                continue
            primitive += 1
            r = R
            prev = (10*R//D)  # initial digit for wrap check
            first = prev
            r = 10*R % D
            for _ in range(1,H):
                d,r = divmod(10*r,D)
                if abs(d-prev) != 1:
                    break
                prev = d
            else:
                assert r == R
                if abs(prev-first) == 1:
                    accepted += 1
    return total, primitive, accepted

print('closure and local data:', info)
print('even-order necessary denominators:', len(rows))
assert len(set(rows)) == len(rows)
fail = []
remaining = []
for q,H in sorted(rows):
    D = q*q
    best = min((walk_count(t)*((D+10**t-1)//10**t),t)
               for t in range(1,len(str(D))+1))
    if best[0] < H:
        fail.append((q,H,*best))
    else:
        remaining.append((q,H,*best))
print('excluded by prefix cardinality:',len(fail))
print('largest excluded (q,H,bound,t):',fail[-1])
print('survivors (q,H,bound,t):',remaining)
for q,H,bound,t in remaining:
    result = check(q,H,t)
    print('exact cyclic test (q,total,primitive,accepted):',q,*result)
    assert result[2] == 0
print('ALL even-order necessary denominators excluded through largest prime', LIMIT)
