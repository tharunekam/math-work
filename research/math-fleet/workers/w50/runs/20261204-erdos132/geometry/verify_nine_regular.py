"""Nine fixed regular-host vertices in an eight-distance configuration."""
from collections import Counter
from itertools import combinations
from verify_eleven_circular import check

CASES = [(10,181,22,9),(11,331,38,8),(12,73,7,10),(13,79,12,8),
         (14,113,2,7),(15,31,3,8),(16,97,19,5),(17,103,3,4)]

def extensions(n,p,g):
    powers = [pow(g,i,p) for i in range(2*n)]
    def tr(k):
        return (powers[k%(2*n)] + powers[-k%(2*n)]) % p
    def site(t,j):
        return t*powers[j%(2*n)]%p,t*powers[-j%(2*n)]%p
    def sq(x,y):
        return (x[0]-y[0])*(x[1]-y[1])%p
    old = {(2-tr(2*i))%p for i in range(1,n//2+1)}
    host = [site(1,2*i) for i in range(n)]
    center = (0,0)
    extra = set()
    for j in range(n):
        for t in range(1,p):
            x = site(t,j)
            if x in host:
                continue
            values = [sq(x,y) for y in host]
            kept = sum(v in old for v in values)
            fresh = Counter(v for v in values if v not in old)
            if kept + sum(sorted(fresh.values(),reverse=True)[:8-len(old)]) >= 9:
                assert kept == (3 if n == 10 else 6)
                extra.add(x)
    maximum = 0
    for B in combinations(host,9):
        free = list(set(host)-set(B)) + [center] + sorted(extra)
        palettes = {frozenset(old | {sq(x,y) for y in B}) for x in extra}
        for S in palettes:
            if len(S)>8:
                continue
            assert len(S)==8
            points = [x for x in free if all(sq(x,y) in S for y in B)]
            def visit(chosen,pool,off):
                nonlocal maximum
                if off:
                    maximum = max(maximum,9+len(chosen))
                for i,x in enumerate(pool):
                    visit(chosen+[x],[y for y in pool[i+1:] if sq(x,y) in S],
                          off or x in extra)
            visit([],points,False)
    return maximum

if __name__ == "__main__":
    for n,p,g,expected in CASES:
        assert check(n,p,g)==expected
        print("axis cap",n,p,g,expected)
        if n in (10,12):
            bound = extensions(n,p,g)
            assert bound == (11 if n==10 else 12)
            print("off-host maximum",n,bound)
