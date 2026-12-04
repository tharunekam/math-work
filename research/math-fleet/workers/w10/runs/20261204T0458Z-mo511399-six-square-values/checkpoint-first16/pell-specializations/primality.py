"""Small, bounded Pocklington certificates for cofactors beyond deterministic 64-bit primality."""
from functools import cache
from math import gcd,isqrt,prod
from sympy import factorint,isprime
@cache
def certify(n):
 n=int(n)
 if n<2**64:return {'n':n,'method':'deterministic-64bit'} if isprime(n) else None
 if not isprime(n):return None
 fac={int(p):int(e) for p,e in factorint(n-1,limit=50000).items()}
 used=[];F=1
 for p,e in sorted(fac.items(),reverse=True):
    pr=certify(p)
    if not pr:continue
    witness=next((a for a in range(2,128) if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1),None)
    if witness is None:continue
    used.append({'p':p,'e':e,'a':witness,'prime_certificate':pr});F*=p**e
    if F>isqrt(n):return {'n':n,'method':'Pocklington','F':F,'factors':used}
 return None
