"""Finite tests of local row and large-Fibonacci shift bookkeeping."""
from math import gcd, comb, isqrt
from collections import Counter
import json
N=30000
prime=bytearray(b'\1')*(N+1);prime[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
    if prime[p]: prime[p*p::p]=b'\0'*((N-p*p)//p+1)
f=[0,1]
while f[-1]<=N:f.append(f[-2]+f[-1])
c=[1,1]
while c[-1]<=N:
    t=len(c)-1;c.append(c[-1]*(4*t+2)//(t+2))
assert c==[comb(2*t,t)//(t+1) for t in range(len(c))]
mods=[2,4,6,10,12,14,18,30,42,60,70,90,105*2,231*2,330,420]
periods=predicates=checks=exceptional=0
for M in mods:
    x,y=0,1; states=[]
    while True:
        states.append((x,y));x,y=y,(x+y)%M
        if (x,y)==(0,1):break
    P=len(states);periods+=1
    assert len(set(states))==P
    vals={x for x,y in states}
    assert vals=={f for f in [s[0] for s in states[1:]]+[states[0][0]]}
    # compare existence in one full period to an independent integer inventory
    # obtained by iterating exact Fibonacci values to P+2.
    u,v=0,1;exact=[]
    for k in range(P+2):
        if k>=2:exact.append(u%M)
        u,v=v,u+v
    assert set(exact)==vals
    A={}
    for R in range(M):
        A[R]={t for t in range(1,len(c)-1) if any(gcd(R-a-c[t],M)==1 for a in vals)}
        for t in range(1,len(c)-1):
            assert (t in A[R])==any(gcd(R-a-comb(2*t,t)//(t+1),M)==1 for a in exact)
            predicates+=1
    # Each represented triple at small n obeys the local constraint exactly.
    for s in range(2,len(f)-1):
        for t in range(1,len(c)-1):
            h=f[s]+c[t]
            if h+3>N:continue
            for p in range(3,N-h+1,2):
                if not prime[p]:continue
                R=(p+h)%M
                if t not in A[R]:
                    assert M%p==0; exceptional+=1
                checks+=1
# Test large-shift distinctness independently of numerical primality.
# Choose high Fibonacci indices [j,j+20]; Catalans <= floor(F_j/4).
f2=[0,1]
for _ in range(140):f2.append(f2[-1]+f2[-2])
shift_tests=0
for j in range(8,110):
    cs=[];t=1
    while (v:=comb(2*t,t)//(t+1))<=f2[j]//4:cs.append(v);t+=1
    shifts=[f2[s]+v for s in range(j,j+21) for v in cs]
    assert len(shifts)==len(set(shifts));shift_tests+=len(shifts)
print(json.dumps(dict(moduli=len(mods),periods=periods,row_predicates=predicates,registered_triple_checks=checks,nonadmissible_row_prime_divides_modulus=exceptional,distinct_shift_checks=shift_tests),sort_keys=True))
