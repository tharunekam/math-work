"""Compare the complete moment-curve shift formula with all unordered pair sums."""
from collections import Counter
from itertools import combinations_with_replacement, product


def verify(p):
    curve = [(x,x*x%p,x**3%p) for x in range(p)]
    pairs = {tuple((a+b)%p for a,b in zip(u,v))
             for u,v in combinations_with_replacement(curve,2)}
    differences = {tuple((a-b)%p for a,b in zip(u,v))
                   for u in curve for v in curve}
    observed = Counter(tuple((a-b)%p for a,b in zip(u,v))
                       for u in pairs for v in pairs)
    assert len(pairs) == p*(p+1)//2
    squares = {x*x%p for x in range(p)}
    chi = lambda x: 0 if x%p==0 else 1 if x%p in squares else -1
    extreme = 0
    for a,b,c in product(range(p),repeat=3):
        if a:
            h = b*pow(a,-1,p)%p
            k = (h*h + a*a*pow(3,-1,p) - 4*c*pow(3*a,-1,p))%p
            assert (k==0) == ((a,b,c) in differences)
            expected = sum((x*x-k)%p in squares and ((x-a)**2-k)%p in squares
                           for x in range(p))
        elif b:
            expected = (p+1+chi(2*b)+chi(-2*b))//4
        else:
            expected = 0 if c else len(pairs)
        assert expected == observed[a,b,c], (p,a,b,c,expected,observed[a,b,c])
        if (a,b,c) not in differences:
            extreme = max(extreme,expected)
            assert max(0,4*expected-p-6)**2 <= 9*p
    return p**3, extreme


if __name__ == "__main__":
    primes = [5,7,11,13,17,19,23,29,31]
    results = [verify(p) for p in primes]
    print(f"{sum(n for n,_ in results)} field shifts checked over {len(primes)} primes.")
    print("Maximum off-difference overlaps:", list(zip(primes,(r for _,r in results))))
