from itertools import product
from math import prod
from fractions import Fraction as F

density_checks = interval_checks = prime_checks = 0
for primes in [(2,3),(2,3,5),(2,3,5,7),(2,3,5,7,11)]:
    Q=prod(primes)
    counts=[sum(a%p==0 for p in primes) for a in range(Q)]
    law=[F(counts.count(k),Q) for k in range(len(primes)+1)]
    tilt=[F(1)]
    for p in primes:
        out=[F(0)]*(len(tilt)+1)
        for k,w in enumerate(tilt):
            out[k]+=w*F(p-1,p+1)
            out[k+1]+=w*F(2,p+1)
        tilt=out
    Z=prod(F(p+1,p) for p in primes)
    for k,w in enumerate(law):
        assert tilt[k]==2**k*w/Z
        density_checks+=1
    for lo in range(1,len(primes)+1):
        S={a for a,k in enumerate(counts) if k>=lo}
        for J in [Q-1,Q,2*Q+1,3*Q+17,11*Q+3]:
            for n0 in [0,1,Q//2,Q-1]:
                chosen=[j for j in range(J+1,2*J+1) if (n0-j)%Q in S]
                K=len(chosen)
                assert abs(K-F(J*len(S),Q))<=len(S)
                interval_checks+=1
                for p in [13,17,19,23,29,31]:
                    for n in [n0+Q*(2*J+1),n0+Q*(2*J+123)]:
                        hits=sum((n-j)%p==0 for j in chosen)
                        assert hits*p>=K-len(S)*p
                        prime_checks+=1
print(f'density_checks={density_checks} interval_checks={interval_checks} prime_checks={prime_checks}')
