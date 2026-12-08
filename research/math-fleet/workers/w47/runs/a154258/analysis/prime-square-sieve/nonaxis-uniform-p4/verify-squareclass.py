from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

F = [0, 1]
for k in range(2, 1002):
    F.append(F[-1] + F[-2])
P = [p for p in range(2, F[20]+1) if all(p%k for k in range(2, isqrt(p)+1))]
def squarefree_part(n):
    d = 1
    for p in P:
        if p*p > n:
            break
        parity = 0
        while n%p == 0:
            n //= p
            parity ^= 1
        if parity:
            d *= p
    return d*n

rows = []
for t in range(5, 21):
    f = F[t]
    seen = set()
    for n in range(f*f+1, f*f+f):
        D = squarefree_part(n)
        assert D > 1 and D not in seen
        k = isqrt(n//D)
        assert D*k*k == n
        seen.add(D)
    rows.append({'t':t, 'interval_length':f-1, 'distinct_squareclasses':len(seen)})
spacing_checks = 0
for t in range(5, 1001):
    f = F[t]
    for D in range(1, 257):
        low = isqrt(f*f//D)+1
        high = isqrt((f*f+f-1)//D)
        assert high < low+1
        if D == 1:
            assert high < low
        spacing_checks += 1
print(json.dumps({'scope':'Independent integer factorization and isqrt replay of one-per-squareclass in (F_t^2,F_t^2+F_t); finite check, not an analytic or Lean verdict', 'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(), 'factorized_integers':sum(x['interval_length'] for x in rows), 'distinct_squareclasses':sum(x['distinct_squareclasses'] for x in rows), 'spacing_checks':spacing_checks, 'rows':rows, 'exit':0}, indent=2))
