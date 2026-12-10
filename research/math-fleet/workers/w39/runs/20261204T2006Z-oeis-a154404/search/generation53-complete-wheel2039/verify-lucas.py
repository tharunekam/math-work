# Pure-integer verification of the two exact six-triple targets.
# No primality oracle, probabilistic assumption, or finite-base completeness theorem.
import json
from math import comb, gcd, prod
from functools import lru_cache
from pathlib import Path

CERT = {int(n): (a, [(int(q), e) for q, e in fs])
        for n, (a, fs) in json.loads(Path('lucas.json').read_text()).items()}
TARGETS = [8469140055543993475, 8592712445450368885]

@lru_cache(None)
def verify_prime(n):
    if n == 2:
        return True
    a, fs = CERT[n]
    assert 1 < a < n and n > 2 and fs
    assert all(2 <= q < n and e >= 1 for q, e in fs)
    assert sorted(set(q for q, _ in fs)) == [q for q, _ in fs]
    assert prod(q**e for q, e in fs) == n-1
    assert all(verify_prime(q) for q, _ in fs)
    assert pow(a, n-1, n) == 1
    assert all(gcd(pow(a, (n-1)//q, n)-1, n) == 1 for q, _ in fs)
    return True

def composite_certificate(n):
    assert n > 2 and n % 2
    for d in range(3, min(2040, n), 2):
        if n % d == 0:
            return ('divisor', d)
    d, k = n-1, 0
    while d % 2 == 0:
        d //= 2
        k += 1
    for a in range(2, min(101, n)):
        if pow(a, n-1, n) != 1:
            return ('fermat', a)
        x = pow(a, d, n)
        if x != 1 and all(pow(x, 2**j, n) != n-1 for j in range(k)):
            return ('strong', a)
    raise AssertionError(('uncertified', n))

assert all(verify_prime(n) for n in CERT)
for N in TARGETS:
    F = [0, 1]
    while F[-1] <= N-3:
        F.append(F[-1]+F[-2])
    C = [0]
    t = 1
    while (v := comb(2*t, t)//(t+1)) <= N-3:
        C.append(v)
        t += 1
    pairs = [(s,t,N-F[s]-C[t]) for s in range(2,len(F)-1)
             for t in range(1,len(C)) if N-F[s]-C[t]>=3]
    seen = {}
    triples = []
    for s,t,p in pairs:
        if p not in seen:
            if p % 2 == 0:
                seen[p] = ('even', 2)
            elif p in CERT:
                assert verify_prime(p)
                seen[p] = ('prime', 0)
            else:
                seen[p] = composite_certificate(p)
        if seen[p][0] == 'prime':
            triples.append([s,t,p])
    hist = {k:sum(v[0]==k for v in seen.values()) for k in ('even','divisor','fermat','strong','prime')}
    assert len(triples)==6 and hist['prime']==6
    print(json.dumps({'n':N,'eligible_pairs':len(pairs),'distinct_residuals':len(seen),'classification':hist,'triples':triples},separators=(',',':')))
print('PASS',len(CERT),'non-base Lucas nodes; all indexed pairs certified')
