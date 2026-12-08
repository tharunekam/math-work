from collections import Counter
from math import isqrt

def fib(n):
    if n == 0:
        return (0, 1)
    a, b = fib(n // 2)
    c, d = a * (2*b-a), a*a+b*b
    return (d, c+d) if n % 2 else (c, d)

counts = dict(ordinary=0, squared=0, spacing=0, cylinders=0, periods=0, ordinaryMax=0, squaredMax=0)
for L in range(3, 91):
    lows = [fib(a)[0] for a in range(L,2*L+1)]
    highs = [fib(b)[0] for b in range(5*L,6*L+1)]
    A = lows[-1]
    assert highs[0] > A*A+A and fib(5*L-1)[0] > A
    for B in highs:
        assert isqrt(B-A) >= A and B-A > A*A and B > A*A
        assert B*B-A*A > (B-1)**2
        counts['spacing'] += 3
    for k, key in ((1,'ordinary'),(2,'squared')):
        values = sorted(B**k-a**k for a in lows for B in highs)
        assert all(0 < x < y for x,y in zip(values,values[1:]))
        counts[key] += len(values)
    for P in (3,8,16,20,24,240,31920):
        for a in range(L,2*L+1):
            n = (6*L-a)//P - (5*L-1-a)//P
            assert (L+1)//P <= n <= (L+P)//P
            counts['cylinders'] += 1
for p in range(7,2000):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    # Matrix identity tests via exact fast doubling, independent of sequential cycle enumeration.
    # The full Fibonacci period divides p-1 in the split case and 2(p+1) otherwise.
    bound = p-1 if pow(5,(p-1)//2,p)==1 else 2*(p+1)
    n = next(k for k in range(1,bound+1) if bound%k==0 and tuple(v%p for v in fib(k)) == (0,1))
    vals = [fib(k)[0]%p for k in range(n)]
    o = max(Counter(vals).values()); s = max(Counter(v*v%p for v in vals).values())
    assert o <= 8 and s <= 16
    counts['ordinaryMax'] = max(counts['ordinaryMax'],o)
    counts['squaredMax'] = max(counts['squaredMax'],s)
    counts['periods'] += 1
import json
print(json.dumps(counts,sort_keys=True))
