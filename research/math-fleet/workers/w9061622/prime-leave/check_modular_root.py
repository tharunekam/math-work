"""Exhaust labelled regular graphs at the odd prime orders 3, 5 and 7."""
from itertools import combinations
from collections import Counter
import json


def regular_graphs(n,k):
    rows=[0]*n
    def fill(i):
        if i==n:
            yield tuple(rows)
            return
        needed=k-rows[i].bit_count()
        options=[v for v in range(i+1,n) if rows[v].bit_count()<k]
        if needed<0 or len(options)<needed: return
        for added in combinations(options,needed):
            for v in added:
                rows[i]|=1<<v
                rows[v]|=1<<i
            yield from fill(i+1)
            for v in added:
                rows[i]^=1<<v
                rows[v]^=1<<i
    yield from fill(0)


def matmul(a,b,p):
    bt=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col))%p for col in bt] for row in a]


def power(a,e,p):
    n=len(a)
    out=[[int(i==j) for j in range(n)] for i in range(n)]
    while e:
        if e%2: out=matmul(out,a,p)
        a=matmul(a,a,p)
        e//=2
    return out


def circulant(a):
    n=len(a)
    return all(a[i][j]==a[(i+1)%n][(j+1)%n] for i in range(n) for j in range(n))


def check(p,k):
    result=Counter()
    target=[[k*k*int(i==j)%p for j in range(p)] for i in range(p)]
    for rows in regular_graphs(p,k):
        result['regular']+=1
        a=[[row>>j&1 for j in range(p)] for row in rows]
        square=[[(rows[i]&rows[j]).bit_count() for j in range(p)] for i in range(p)]
        cyclic=circulant(square)
        if cyclic:
            result['square_circulant']+=1
            assert circulant(a)
        eligible=power(square,p,p)==target
        if eligible:
            result['square_power_scalar']+=1
            recovered=power(square,(p+1)//2,p)
            assert all(recovered[i][j]==k*a[i][j]%p for i in range(p) for j in range(p))
        assert not cyclic or eligible
        if max(square[i][j] for i in range(p) for j in range(i))<=1:
            result['C4_free']+=1
            assert k<=2 or not cyclic
    return dict(p=p,k=k,**result)


if __name__=='__main__':
    print(json.dumps([check(p,k) for p in [3,5,7] for k in range(2,p,2)],indent=2))
