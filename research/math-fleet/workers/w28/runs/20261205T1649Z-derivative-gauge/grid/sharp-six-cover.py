"""Generate an integer interval certificate for the sharp k=6 bin ratio."""
from fractions import Fraction
from math import ceil, prod

primes = [2,3,5,7,11,13,17]
D = prod(primes)
atoms = [(1,1)]
for p in primes:
    atoms = [(p*a, (p-1)*w) for a,w in atoms] + [((p-1)*a,w) for a,w in atoms]
atoms = [(64*a,w) for a,w in atoms]

def counts(l,r,j):
    lower = sum(w for v,w in atoms if r+j*D <= v < l+(j+1)*D)
    upper = sum(w for v,w in atoms if l+j*D <= v < r+(j+1)*D)
    return lower, upper

def choose(l,r):
    bounds = [(j, *counts(l,r,j)) for j in range(-4,4)]
    hi, lower, _ = max(bounds,key=lambda e:e[1])
    lo, _, upper = min(bounds,key=lambda e:e[2])
    if 15*lower >= 499*upper:
        return hi,lo,lower,upper

def cover():
    begin, end = 40*D,56*D
    rows = []
    while begin <= end:
        lo,hi = begin,end
        assert choose(lo,lo) is not None
        while lo < hi:
            mid = (lo+hi+1)//2
            if choose(begin,mid) is None:
                hi = mid-1
            else:
                lo = mid
        rows.append((begin,lo,*choose(begin,lo)))
        begin = lo+1
    return rows

if __name__ == '__main__':
    rows = cover()
    print(len(rows), "closed integer intervals")
    for row in rows:
        print(*row)
    x = Fraction(14,19); z = ceil(64*D*x)
    print("attainment",z,[counts(z,z,j)[0] for j in range(-4,4)])
