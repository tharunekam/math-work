from fractions import Fraction as F
from itertools import product
from math import gcd

def slope(r,s):
    return r*(s-1)**2/(s*(r+1)**2)

tests=0
for a in range(2,41):
    for b in range(1,a):
        if gcd(a,b)!=1:continue
        t=F(a,b);seen={}
        for m,n in product(range(10),range(1,10)):
            r,s=t**m,t**n;v=slope(r,s)
            assert v==slope(1/r,s)==slope(r,1/s)==slope(1/r,1/s)
            assert v not in seen
            seen[v]=(m,n);tests+=1
print(tests, 'exact cyclic rows with both inversions and zero first exponents')
