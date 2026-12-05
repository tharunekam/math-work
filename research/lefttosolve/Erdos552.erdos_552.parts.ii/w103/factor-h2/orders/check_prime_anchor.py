"""Exhaustively check all adjacencies and vertex pairs in explicit prime-field graphs."""
from itertools import combinations
from math import isqrt
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check(k, p):
    assert prime(p) and k < p
    n = (k+1) * p
    rows = []
    for i in range(k+1):
        for x in range(p):
            neighbors = {j*p+(i*j-x) % p for j in range(k+1) if i != j}
            assert len(neighbors) == k and i*p+x not in neighbors
            rows.append(sum(1 << z for z in neighbors))
    zeros = common = 0
    for u, v in combinations(range(n), 2):
        i, x = divmod(u, p)
        j, y = divmod(v, p)
        expected = i != j and (x+y-i*j) % p == 0
        assert ((rows[u] >> v) & 1) == ((rows[v] >> u) & 1) == int(expected)
        codegree = (rows[u] & rows[v]).bit_count()
        assert codegree <= 1
        if codegree:
            common += 1
        else:
            zeros += 1
    assert common == n * k * (k-1) // 2
    return dict(k=k,p=p,order=n,degree=k,checked_pairs=zeros+common,
                pairs_with_zero_codegree=zeros,pairs_with_one_common_neighbor=common)


if __name__ == '__main__':
    degrees = [*range(13),14,16,18,20,22,24,28,30,32]
    cases = [check(k,p) for k in degrees for p in [z for z in range(k+1,2*k+15) if prime(z)][:2]]
    print(json.dumps(dict(construction='x+y=i*j over the prime field, with different class labels',
                          cases=cases,total_pairs=sum(c['checked_pairs'] for c in cases)), indent=2))
