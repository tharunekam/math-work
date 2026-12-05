#!/usr/bin/env python3
"""Integer-only grid, difference-product, and threshold audit; optional factorizations."""
from math import prod
from itertools import combinations
from hashlib import sha256
import json

def fib_pair(k):
    if not k:
        return 0, 1
    a, b = fib_pair(k//2)
    c, d = a*(2*b-a), a*a+b*b
    return (d,c+d) if k%2 else (c,d)

def f(k):
    return fib_pair(k)[0]

def shifts(h, parity):
    pairs = [(6*h+3-parity+3*i,2+3*j) for i in range(h) for j in range(h)]
    a = [f(s)+f(t)**2 for s,t in pairs]
    assert len(set(a)) == h*h
    assert all(x%2 == 1-parity for x in a)
    assert all(f(t)%2 == 1 for s,t in pairs)
    assert max(a) < 2**(9*h)
    return a

def audit_grid(h,parity):
    a = shifts(h,parity)
    D = [prod(abs(x-y) for y in a if x != y) for x in a]
    T1 = 1+max(x+d for x,d in zip(a,D))
    T2 = 1+max(x+d*d for x,d in zip(a,D))
    assert T1 <= 2**(9*h**3)
    assert T2 <= 2**(18*h**3)
    return {'h':h,'input_parity':parity,'size':len(a),'max_shift':max(a),
            'matching_threshold_bits':T1.bit_length(),
            'independence_threshold_bits':T2.bit_length(),
            'independence_threshold_sha256':sha256(T2.to_bytes((T2.bit_length()+7)//8,'big')).hexdigest()}

def factor_audit():
    from sympy import factorint, Matrix, isprime
    records=[]
    for h in (1,2):
        for parity in (0,1):
            a = shifts(h,parity)
            D=[prod(abs(x-y) for y in a if x!=y) for x in a]
            T=max(3+max(a),1+max(x+d*d for x,d in zip(a,D)))
            n=T+(parity-T)%2
            R=[n-x for x in a]
            factors=[factorint(r) for r in R]
            assert all(prod(int(p)**e for p,e in z.items())==r and all(isprime(p) for p in z) for r,z in zip(R,factors))
            P=sorted(set().union(*(z.keys() for z in factors)))
            V=Matrix([[z.get(p,0) for p in P] for z in factors])
            assert V.rank()==len(R)
            buckets=[max(range(len(R)),key=lambda i:factors[i].get(p,0)) for p in P]
            A=[[prod(int(p)**factors[i].get(p,0) for p,k in zip(P,buckets) if k==j) for j in range(len(R))] for i in range(len(R))]
            assert all(A[i][i]>prod(A[i][j] for j in range(len(R)) if i!=j) for i in range(len(R)))
            assert all(prod(A[i])==r for i,r in enumerate(R))
            records.append({'h':h,'parity':parity,'n':str(n),'residuals':[str(r) for r in R],
                            'factorizations':[{str(p):int(e) for p,e in z.items()} for z in factors],
                            'valuation_rank':int(V.rank())})
    return records

if __name__=='__main__':
    print(json.dumps({'grid':[audit_grid(h,p) for h in range(1,17) for p in (0,1)],'factor_audit':factor_audit()},indent=2))
