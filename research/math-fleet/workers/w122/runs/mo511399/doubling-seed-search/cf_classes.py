"""Generate all square classes admitted by the middle factor of each fixed input."""
from math import gcd,prod
import sys
from sympy import factorint,isprime
lo,hi=map(int,sys.argv[1:])
for x in range(lo,hi+1):
    facX=factorint(x)
    factors=factorint((x+1)*(x*x+3*x+1))
    assert prod(p**e for p,e in factors.items())==(x+1)*(x*x+3*x+1)
    assert all(isprime(p) for p in factors)
    sf=prod(p for p,e in factorint(x+1).items() if e%2)
    ds=[1]
    for p in factors:
        if gcd(p,4*x)==1:
            ds += [p*d for d in ds]
    for d in sorted(ds):
        if d%(4 if x%2 else 8)!=1:continue
        if any(p!=2 and pow(d,(p-1)//2,p)!=1 for p in facX):continue
        e=sf*d//gcd(sf,d)**2
        if any(e%p==0 and p!=2 and pow(-x,(p-1)//2,p)!=1 for p in factors):continue
        if not any((e*y*y-(1+x))%8==0 for y in range(8)):continue
        print(x,d,e)
