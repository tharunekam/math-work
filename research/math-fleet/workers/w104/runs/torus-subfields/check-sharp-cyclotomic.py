"""Check the cyclotomic constant, the point-count inequality and the boundary implication."""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod

def factors(n):
    out = []
    i = 2
    while i*i <= n:
        if n%i == 0:
            out.append(i)
            while n%i == 0:
                n //= i
        i = 3 if i==2 else i+2
    return out+([n] if n>1 else [])

z = Fraction(1,16)
assert (1+z)/(1-z**3/(1-z)) == Fraction(4080,3839) < Fraction(16,15)
for n in range(8,8193,8):
    primes = factors(n)
    phi = n
    for p in primes:
        phi = phi//p*(p-1)
    c = Fraction(1)
    for a in range(len(primes)+1):
        for subset in combinations(primes,a):
            v = (1 << (n//prod(subset)))-1
            c *= Fraction(1,v) if a%2 else v
    assert c.denominator == 1
    c = c.numerator
    Q = 1 << (n//2)
    assert 15*c < 16*(1<<phi) and (Q+1)%c==0 and gcd(c,6)==1
    assert n != 8*phi
for k in range(2,10001):
    # The point-count numerator is increasing above this integer endpoint.
    y = (225*k*k+15)//16
    assert y*y+1-(14*k*k-6*k+2)*y-16*k*k>0
    assert 2*y>14*k*k-6*k+2
print("1024 exact cyclotomic factors checked; 9999 point-count endpoints checked")
print("sharp universal finite-product bound 4080/3839 < 16/15")
