from math import gcd
from collections import Counter
from itertools import product
from functools import lru_cache
W=720720; B=92820
Q=(17,19,31)
T=[t for t in range(720) if gcd(t,720)==1 and t%30 in (19,29)]
def tau(n):
    return sum(1+(i*i!=n) for i in range(1,__import__('math').isqrt(n)+1) if n%i==0)
@lru_cache(None)
def tests(powers):
    M=W
    for q,h in zip(Q,powers):M*=q**h
    mult=1
    for h in powers:mult*=h+1
    return [(j,2*tau(gcd(W,j))) for j in range(1,2*tau(M)-2) if 2*tau(gcd(W,j))*mult>j+2]
@lru_cache(None)
def fail(c,powers):
    for j,b in tests(powers):
        v=b
        for q,h,x in zip(Q,powers,c):
            a=gcd(x-j,q**h); v*=tau(a)
        if v>j+2:return j
    return 0
base=(1,1,1); weights=Counter(); failed=Counter(); survives=Counter(); group=Counter()
for t in T:
    A=[Counter((2*pow(B,t-1,q)+2*pow(a,6,q)-2)%q for a in range(1,q)) for q in Q]
    for c in product(*(list(a) for a in A)):
        w=A[0][c[0]]*A[1][c[1]]*A[2][c[2]];weights[c]+=w;j=fail(c,base);failed[j]+=w
        if not j: survives[c]+=w;group[t%30]+=w
print('base',len(T),len(weights),sum(weights.values()),len(survives),sum(survives.values()),sorted(group.items()),sorted(failed.items()))
powers=(2,2,1); count=0; weight=0; f=Counter(); rows=Counter()
for c,w in sorted(survives.items()):
    for a,b in product(range(17),range(19)):
        C=(c[0]+17*a,c[1]+19*b,c[2]);j=fail(C,powers);f[j]+=w
        if not j: count+=1;weight+=w;rows[c]+=1
print('lift',len(tests(powers)),len(survives)*323,sum(survives.values())*323,count,weight,sorted(f.items()))
print('rows', sorted(rows.items()))
# find explicit uniform higher-power witness rows at 17 and 19
for j in (14,28,30):
    c=j%17; a=[i for i in range(1,289) if i%17 and (2*pow(i,6,289)-2)%289==j%289]; print('17square',j,a)
