"""Exact densities and the cross-degree binary-weight obstruction."""
from fractions import Fraction
from math import isqrt,lcm
primes={24:(3,5,7,13,17,241),40:(3,5,11,17,31,41,61681),48:(3,5,7,13,17,97,241,257,673),60:(3,5,7,11,13,31,41,61,151,331,1321)}
def phi(v,ps):
    t=v
    for p in set(ps):
        assert all(p%i for i in range(2,isqrt(p)+1))
        if v%p:continue
        t=t//p*(p-1)
        while v%p==0:v//=p
    assert v==1
    return t
bl=2**30+2**15+1
for x in (bl,pow(bl,-1,2**60-1)):
    assert not ({(x<<i)%(2**20-1) for i in range(60)} & {(-2**i)%(2**20-1) for i in range(20)})
assert (bl%(2**20-1)).bit_count()==3
assert all(((-2**i)%(2**60-1)).bit_count()==59 for i in range(60))
for dims,den in [((40,48),1689817516395724800000),((24,40,60),802268448030720000000000),((40,48,60),6624760591277799505920000000000)]:
    L=lcm(*(2**k-1 for k in dims)); period=lcm(*dims)
    assert len({(-2**i)%L for i in range(period)})==period
    assert Fraction(period,phi(L,sum((primes[k] for k in dims),())))==Fraction(1,den)
    print(dims,'unit fraction 1/'+str(den))
print('all 120-multiple good exponents have weight >=59')
