import math,json

def sieve(n):
    a=bytearray(b'\x01')*(n+1);a[:2]=b'\x00\x00'
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return [i for i,x in enumerate(a) if x]

out=[]
for X,B,Y,Q in [(29,12,3,9),(80,30,5,18),(250,60,7,39),(401,30,11,54)]:
    K=(4*X*X+B)//(Q*Q)
    primes=sieve(2*X+1);roots=[p for p in primes if X<=p<=2*X]
    direct=set(); transformed=set(); pd=0; kq=0; spacing_checks=0; large_direct=0; large_pairs=0
    for d in range(-B,B+1,2):
        if d==0:continue
        actual=set(); via=set(); all_large=set(); all_large_via=set()
        for m in roots:
            for q in primes:
                if q<=Y:continue
                if q*q>m*m+d:break
                pd+=1
                if (m*m+d)%(q*q)==0:actual.add(m)
        for q in primes:
            if not(Y<q<=Q):continue
            r=[a for a in range(q*q) if (a*a+d)%(q*q)==0 and a%q]
            assert len(r)<=2
            for a in r:
                for m in range(X+(a-X)%(q*q),2*X+1,q*q):
                    if m in roots:via.add(m)
        for m in range(X,2*X+1):
            N=m*m+d
            for q in range(Q+1,math.isqrt(N)+1):
                large_direct+=1
                if N%(q*q)==0:all_large.add((m,q,N//(q*q)))
        for k in range(1,K+1):
            nlo=X*X+d; nhi=4*X*X+d
            lo=max(Q+1,math.isqrt(max(0,(nlo-1)//k))+1)
            hi=math.isqrt(nhi//k)
            pairs=[]
            for q in range(lo,hi+1):
                kq+=1
                s=k*q*q-d
                m=math.isqrt(s)
                if X<=m<=2*X and m*m==s:
                    all_large_via.add((m,q,k));pairs.append((m,q))
                    if m in roots and q in primes:via.add(m)
            # Exact integer form of count <= 1 + 36B/sqrt(k).
            count=max(0,len(pairs)-1)
            assert count*count*k <= (36*B)**2
            spacing_checks+=1
        assert all_large==all_large_via
        assert actual==via
        large_pairs+=len(all_large)
        direct.update((m,d) for m in actual);transformed.update((m,d) for m in via)
    assert direct==transformed
    out.append(dict(X=X,B=B,Y=Y,Q=Q,K=K,prime_roots=len(roots),root_offset_pairs=len(direct),direct_prime_division_tests=pd,direct_large_integer_tests=large_direct,transformed_kq_tests=kq,large_integer_solutions=large_pairs,spacing_checks=spacing_checks))
print(json.dumps(dict(cases=out,exit=0),indent=2))
