"""Exact numerical checks of the localized moment identities on short translated slabs."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm

def check(n):
    divisors=range(1,n+1)
    harmonic=sum(Fraction(1,d) for d in divisors)
    for k in (1,2,3,4):
        weights=Counter(lcm(*t) for t in product(divisors,repeat=k))
        assert sum(weights.values())==n**k
        volume=sum(Fraction(w,q) for q,w in weights.items())
        assert volume<=harmonic**(2**k-1)
        for u in (0,1,37,10**20+3,10**80+19):
            for M in (1,2,7,29):
                actual=sum(sum(x%d==0 for d in divisors)**k for x in range(u+1,u+M+1))
                floors=sum(w*((u+M)//q-u//q) for q,w in weights.items())
                upper=sum(w*(M//q) for q,w in weights.items())+n**k
                assert actual==floors and actual<=upper
if __name__=='__main__':
    for n in range(1,10):
        check(n)
    print('passed: exact translated moments and uniform floor bound, n=1..9, k=1..4, 20 slabs per pair')
