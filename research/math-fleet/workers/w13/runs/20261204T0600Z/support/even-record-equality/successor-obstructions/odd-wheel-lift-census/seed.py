from math import gcd,isqrt,prod
from itertools import product
import json
from sympy import isprime
W=360360;L=2*W;Q=64*27*25*49*121*169
P=[k+1 for k in range(1,L+1) if L%k==0 and k+1>13 and isprime(k+1)]
def tau(n):return sum(1+(k*k!=n) for k in range(1,isqrt(n)+1) if n%k==0)
def cap(M,E):return [((j+2)//(2*tau(gcd(M,E-j)))).bit_length()-1 for j in range(1,25)]
def hits(ell,B):return [sum((ell-1-int(B==p)-j)%p==0 for p in P) for j in range(1,25)]
old=cap(W,0)
# Impose both 29 and 31 hit 16 if absent; force an old feasible choice of B=29.
M=L*29*31
x=next(1+L*k for k in range(29*31) if (1+L*k)%29==17 and (1+L*k)%31==17)
for k in range(1,10_000_000):
    ell=x+M*k
    h=hits(ell,29)
    if all(u<=c for u,c in zip(h,old)) and isprime(ell):
        assert ell%L==1 and ell%29==ell%31==17
        # Independent exhaustive trial division; no assumption of probable primality.
        assert all(ell%d for d in range(2,isqrt(ell)+1))
        print(json.dumps(dict(ell=ell,trial_limit=isqrt(ell),B=29,search_index=k,old_hits={str(j):[p for p in P if (ell-1-int(p==29)-j)%p==0] for j in range(1,25) if h[j-1]},old_caps=old,new_caps=cap(Q,ell-1),Q=Q),sort_keys=True));break
else:raise RuntimeError('no seed')
