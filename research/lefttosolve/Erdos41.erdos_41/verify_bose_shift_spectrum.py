"""Exhaust all shifts of small cubic Bose-Chowla clouds over odd prime fields."""
from collections import Counter
from itertools import combinations_with_replacement, product


def check(p):
    f1,f0 = next((a,b) for a,b in product(range(p),repeat=2)
                 if not any((x**3+a*x+b)%p==0 for x in range(p)))

    def mul(x,y):
        r,s,t = x
        u,v,w = y
        high3,high4 = s*w+t*v,t*w
        return ((r*u-f0*high3)%p,(r*v+s*u-f1*high3-f0*high4)%p,
                (r*w+s*v+t*u-f1*high4)%p)

    def inv(x):
        n = p**3-2
        result = (1,0,0)
        while n:
            if n%2:
                result = mul(result,x)
            x = mul(x,x)
            n //= 2
        return result

    theta = [(i,1,0) for i in range(p)]
    sites = {mul(x,y) for x,y in combinations_with_replacement(theta,2)}
    ratios = {mul(x,inv(y)) for x in theta for y in theta}
    observed = Counter(mul(x,y) for y in map(inv,sites) for x in sites)
    assert len(sites)==p*(p+1)//2 and len(ratios)==1+p*(p-1)
    projective = [(1,0,0)] + [(d,1,0) for d in range(p)]
    quadratics = [(q0,q1,1) for q0,q1 in product(range(p),repeat=2)]
    squares = {i*i%p for i in range(p)}
    extremes = []
    for lam in product(range(p),repeat=3):
        if lam==(0,0,0):
            continue
        actual = observed[lam]
        if lam[1:]==(0,0):
            assert actual == (len(sites) if lam==(1,0,0) else 0)
            continue
        (d,c,_), (b,a,_) = next((m,l) for m in projective
                                 if (l:=mul(m,lam))[2]==0)
        assert (a==c) == (lam in ratios)
        if a==c:
            assert actual==p
            continue
        P,Q = next((P,Q) for Q in quadratics if (P:=mul(lam,Q))[2]==1)
        p0,p1,_ = P
        q0,q1,_ = Q
        D = (a*a%p,(2*a*p1-4*b)%p,(p1*p1-4*p0)%p)
        E = (c*c%p,(2*c*q1-4*d)%p,(q1*q1-4*q0)%p)
        for x,y,z in [D,E]:
            assert (y*y-4*x*z)%p if x else y
        assert any((D[i]*E[j]-D[j]*E[i])%p for i,j in ((0,1),(1,2),(2,0)))
        count = sum((D[0]*t*t+D[1]*t+D[2])%p in squares
                    and (E[0]*t*t+E[1]*t+E[2])%p in squares
                    for t in range(p))
        assert count == actual
        assert max(0,p-2-4*count,4*count-p-8)**2 <= 9*p
        extremes.append(count)
    return p**3-1, (min(extremes),max(extremes))


if __name__ == "__main__":
    primes = (3,5,7,11,13,17)
    results = [check(p) for p in primes]
    print(f"{sum(n for n,_ in results)} multiplicative shifts checked over {len(primes)} fields.")
    print("Nonscalar off-difference ranges:", list(zip(primes,(v for _,v in results))))
