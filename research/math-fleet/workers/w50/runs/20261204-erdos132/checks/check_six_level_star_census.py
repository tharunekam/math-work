"""Exact unordered multiplicity census for the six sharp star models."""
from collections import Counter
import json


roots = [73,1004,2232,4504,8488,11304]
records = []
for m in [101,1001,10001,100001]:
    s = (m-1)//2
    counts = Counter({9*k*k: m-k for k in range(1,m)})
    for j in range(-s,s+1):
        counts[9*j*j+2967488] += 1
    for i, q in enumerate(roots):
        t = 4**i
        for j in range(-s,s+1):
            counts[9*(j-q)**2+1847*t*t] += 1
        for k, previous in enumerate(roots[:i]):
            counts[9*(previous-q)**2+1847*(4**k-t)**2] += 1
        levels = i+1
        n = m+1+levels
        total = sum(counts.values())+levels
        assert total == n*(n-1)//2
        records.append(dict(axis_sites=m,L=levels,n=n,distinct=len(counts)+levels,
                            rare=sum(f<=n for f in counts.values())+levels,unordered_pairs=total))
print(json.dumps(records, indent=2))
