from fractions import Fraction
from math import comb, isqrt
import json

def primes(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]

def allowed(n,p):
    while n:
        if n%p>(p-1)//2:return False
        n//=p
    return True

Y=512
C=[comb(2*t,t)//(t+1) for t in range(Y+1)]
A=[comb(2*t,t) for t in range(Y+2)]
checks=0
for q in primes(101):
    k=0;Q=1
    while Q*q<=Y+2:Q*=q;k+=1
    for t in range(1,Y+1):
        assert 2*C[t]==4*A[t]-A[t+1]
        if C[t]%q:
            assert allowed(t,q) or allowed(t+1,q)
        checks+=1
    count=sum(c%q!=0 for c in C[1:])
    # Count the two shifted index sets in complete q^k blocks.
    bound=2*((Y+2+Q-1)//Q)*((q+1)//2)**k
    assert count<=bound
# Verify product comparison and exact marginal expectations for distinct pairs.
family=[t for t in range(1,129) if (t+1).bit_count()>=4]
ps=primes(31);full=Fraction(1)
for q in ps:full*=Fraction(q-1,q-2)
pair_checks=0
for t in family:
    for j in family:
        if t==j:continue
        weight=Fraction(1);defect=Fraction(1)
        for q in ps:
            f=Fraction(q-1,q-2)
            if (C[t]-C[j])%q==0:weight*=f
            if C[t]%q or C[j]%q:defect*=f
        assert weight*defect>=full
        pair_checks+=1
for q in ps:
    b=sum(C[t]%q!=0 for t in family);N=len(family)
    observed=sum(bool(C[t]%q or C[j]%q) for t in family for j in family if t!=j)
    assert observed<=2*b*(N-1)
print(json.dumps({'carry_and_identity_checks':checks,'small_prime_count_bounds':len(primes(101)),'selected_rows':len(family),'product_pair_checks':pair_checks,'marginal_checks':len(ps),'status':'passed finite algebra checks only'},sort_keys=True))
