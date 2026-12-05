"""Enumerate every labelled graph through order seven and check integer wedge bounds."""
from itertools import combinations
from math import isqrt
import json


def cap(n):
    return (n + isqrt(n*n*(8*max(n-1,0)+1))) // 4


def integer_cap(n):
    if n <= 1:
        return 0
    q = isqrt(2*(n-1))
    return min(n*(2*(n-1)+k*(k+1)) // (4*k) for k in (q,q+1))


def graphs(n):
    edges = list(combinations(range(n),2))
    adjacent = [0]*n
    hist = [0]*(len(edges)+1)
    m = 0
    for step in range(1 << len(edges)):
        if step:
            bit = (step & -step).bit_length()-1
            i,j = edges[bit]
            m += -1 if adjacent[i] & (1 << j) else 1
            adjacent[i] ^= 1 << j
            adjacent[j] ^= 1 << i
        if any((adjacent[i]&adjacent[j]).bit_count()>2 for i,j in edges):
            continue
        degrees = [a.bit_count() for a in adjacent]
        wedges = sum(d*(d-1) for d in degrees)
        assert sum(degrees) == 2*m and wedges <= 2*n*max(n-1,0)
        assert 4*m*m <= 2*n*m + 2*n*n*max(n-1,0)
        assert m <= cap(n) and m*m <= n**3
        for q in range(1,n+2):
            assert 4*q*m <= n*(2*max(n-1,0)+q*(q+1))
        hist[m] += 1
    maximum = max(i for i,count in enumerate(hist) if count)
    return dict(n=n, all=1<<len(edges), eligible=sum(hist), max_edges=maximum,
                attain=hist[maximum], cap=cap(n), hist=hist[:maximum+1])


if __name__ == "__main__":
    rows = [graphs(n) for n in range(8)]
    improved = [[n,cap(n),integer_cap(n)] for n in range(2,10001) if integer_cap(n)<cap(n)]
    result = dict(graphs=rows, improved_count_through_10000=len(improved),
                  first_improvements=improved[:12], last_improvements=improved[-2:])
    print(json.dumps(result, indent=2))
