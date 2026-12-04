"""Proportional height comparison and the ±6 divisor obstruction."""
from joint_height import maps,prime_set,padic
for k in (6,-6):
    r,s=maps(k,1)
    assert r[1]==s[1]
    primes=prime_set(r)|prime_set(s)
    assert primes=={3}
    forward,back=padic(s,r,3),padic(r,s,3)
    assert forward==back==0
    print('k',k,'maps share denominator at degree',len(r[1])-1,'possible shared-content primes',primes,'two opposite 3-adic gcd exponent maxima',forward,back)
