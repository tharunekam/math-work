"""Check the shift obstruction, exact projection densities, and carry arithmetic."""
from fractions import Fraction
from math import gcd,lcm

prime_factors={4:(3,5),8:(3,5,17),12:(3,5,7,13),20:(3,5,11,31,41),24:(3,5,7,13,17,241),40:(3,5,11,17,31,41,61681),48:(3,5,7,13,17,97,241,257,673),60:(3,5,7,11,13,31,41,61,151,331,1321)}

def phi(n,primes):
    number=n;answer=n
    for p in sorted(set(primes)):
        assert all(p%u for u in range(2,int(p**.5)+1))
        if number%p:continue
        answer=answer//p*(p-1)
        while number%p==0:number//=p
    assert number==1
    return answer

def projection(degrees):
    modulus=lcm(*(2**k-1 for k in degrees));period=lcm(*degrees)
    orbit={(-2**j)%modulus for j in range(period)}
    assert len(orbit)==period and all((2**period-1)%(2**k-1)==0 for k in degrees)
    return Fraction(period,phi(modulus,sum((prime_factors[k] for k in degrees),())))

bl=2**30+2**15+1
for d in (bl,pow(bl,-1,2**60-1)):
    forbidden={((d<<j)%(2**20-1)) for j in range(60)}
    assert forbidden.isdisjoint({(-2**i)%(2**20-1) for i in range(20)})
assert (bl%(2**20-1)).bit_count()==3
assert all(((-2**i)%(2**60-1)).bit_count()==59 for i in range(60))
expected={(40,48):1689817516395724800000,(24,40,60):802268448030720000000000,(40,48,60):6624760591277799505920000000000}
for dims,den in expected.items():
    assert projection(dims)==Fraction(1,den)
    print('dimensions',dims,'exact projected density',f'1/{den}')
print('both Bracken-Leander projections excluded at degree 20, all 60 inverse rotations have weight 59')
