"""Exhaustive 2-by-3 rank-two validation of the global spacing argument."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial

m, n, k = 2, 3, 2
N = m*n
matchings = [set(e) for e in combinations(range(N), k)
             if len({v//n for v in e}) == len({v%n for v in e}) == k]
def value(order, gaps):
    costs = [0]*N
    total = 0
    for v, gap in zip(order, gaps):
        total += gap
        costs[v] = total
    return min(sum(costs[v] for v in M) for M in matchings)
def baseline(gaps):
    return sum((k-j)*gaps[j] for j in range(k))
def residual(order, gaps):
    return value(order,gaps)-baseline(gaps)
checked = 0
zeros = 0
gaps = [1,4,2,7,3,5]
for order in permutations(range(N)):
    b = residual(order, gaps)
    assert b >= 0
    zeros += b == 0
    for i in range(N):
        trial = gaps.copy()
        trial[i] += 11
        assert residual(order,trial) >= b
        checked += 1
assert 0 < zeros < factorial(N)
print(f"{checked} residual monotonicity comparisons; {zeros}/{factorial(N)} orderings attain the baseline")
# Verify the new floor against independent first/second derivatives of the
# raw Wästlund occupation recurrence, using exact degree-two Taylor series.
def moments(m,n,k):
    def add(a,b): return tuple(x+y for x,y in zip(a,b))
    def mul(a,b): return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
    def scale(a,s): return tuple(x*s for x in a)
    states = {0:(Q(1),Q(0),Q(0))}
    N=m*n
    for i in range(1,k+1):
        old=states.copy()
        states={}
        empty=old.get(i,(Q(0),)*3)
        for d in range(i):
            prob=old.get(d,(Q(0),)*3)
            if d: prob=add(prob,flux)
            a=Q(N*(i-d), k*(m-d)*(n-k+i))
            val=mul(prob,(1,a,a*a))
            death=Q(i-d,m-d)
            flux=scale(val,death)
            states[d]=scale(val,1-death)
        states[i]=add(flux,empty)
    p=(Q(0),)*3
    for val in states.values(): p=add(p,val)
    assert p[0]==1
    return p[1],2*p[2]-p[1]**2
checks=0
for k in range(1,10):
    for m in range(k,k+10):
        for n in range(k,k+8):
            N=m*n
            d=[Q(N*(k-j+1),k*(N-j+1)) for j in range(1,k+1)]
            g=[Q(N*(k-j+1),k*(m-j+1)*(n-j+1)) for j in range(1,k+1)]
            mean,var=moments(m,n,k)
            r=min(m,n)
            h=[Q(r*(k-j+1),k*(r-j+1)) for j in range(1,k+1)]
            bound=sum(v*v for v in h)
            assert all(x<=y for x,y in zip(d,h))
            assert sum(h)<=mean
            assert var<=sum(g)**2+sum(v*v for v in g)-sum(h)**2
            assert sum(d)<=mean<=sum(g)
            assert Q((k+1)*(2*k+1),6*k)<=bound<=var
            assert var<=sum(g)**2+sum(v*v for v in g)-sum(d)**2
            assert k==1 or bound<var
            checks+=1
print(f"{checks} boards checked by exact normalized physical moments")
