"""Exhaust finite Sidon rulers and check unrounded integer localization, directly."""
from itertools import combinations
from math import isqrt
import json


def inspect(marks):
    # Match the H2 code's mark set even for an empty or singleton input ruler.
    b = {}
    for x,y in combinations(marks,2):
        if y-x in b:
            return None
        b[y-x] = x
    marks = marks if b else []
    checks = 0
    for n in range(1,17):
        E = [x for x in marks if x <= n]
        G = [x for x in marks if x <= 2*n]
        w = {x:isqrt(n//x) for x in E}
        W = sum(w.values())
        S = sum(isqrt(n//base) for i,base in b.items() if 1<=i<=n)
        rows = {x:sum(x < y <= x+n for y in G) for x in E}
        assert S == sum(w[x]*rows[x] for x in E)
        assert (len(E)-1)*W <= 2*S <= 2*len(G)*W
        for limit in range(0,n+1):
            # Any interval of length limit has at most this many Sidon marks.
            D = (1+isqrt(1+8*limit))//2
            small = sum(v for x,v in w.items() if x <= limit)
            assert all(abs(rows[x]-len(E))<=D for x in E if x<=limit)
            assert abs(S-len(E)*W) <= D*small + len(G)*(W-small)
            checks += 1
    D = []
    P = 0
    for k in range(9):
        N = 4**k
        F = sum(x<=N for x in marks)
        S = sum(isqrt(N//base) for i,base in b.items() if i<=N)
        current = sum((2**t)*sum(x<=4**(k-t) for x in marks) for t in range(k+1))
        W = sum(isqrt(N//x) for x in marks if x<=N)
        assert W <= current <= 2*W
        assert not D or current == 2*D[-1]+F
        D.append(current)
        P = 4*P+S
        following = 2*current+sum(x<=4*N for x in marks)
        assert current**2+(4*k+12)*2**k <= 8*P+16*N
        assert 4*P <= following**2
    return checks


if __name__ == '__main__':
    count = checks = 0
    for word in range(1<<14):
        r = inspect([x for x in range(1,15) if word>>(x-1)&1]);
        if r is not None:
            count += 1
            checks += r
    print(json.dumps({'ground_set':[1,14], 'rulers':count, 'horizons':[1,16],
        'localized_checks':checks,'dyadic_scales_checked':9*count,'largest_geometric_horizon':4**8, 'all_exact_integer_checks_passed':True},indent=2))
