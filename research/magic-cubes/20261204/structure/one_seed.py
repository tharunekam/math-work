from math import gcd
from pathlib import Path
from sympy import primerange
import sys
H=int(sys.argv[1]);bound=3*H*H
parts=[1]*(bound+1)
for p in primerange(2,H+2):
    q=p**3
    if q>bound:break
    k=q
    while k<=bound:
        for i in range(k,bound+1,k):parts[i]*=p
        k*=q
first={}
for b in range(2,H+1):
    for a in range(1,b):
        if gcd(a,b)!=1:continue
        u=b-a;v=b*b+a*b+a*a;c=parts[u]*parts[v];D=u*v//c**3
        if D%27==0:D//=27;c*=3
        first.setdefault(D,(a,b,c))
for D,(a,b,c) in sorted(first.items()):print(D,1,a,b,c)
