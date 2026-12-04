from math import gcd, isqrt, prod
from sympy import isprime, factorint, nextprime
from sympy.ntheory.modular import crt
import json

def v2(x):
    assert x > 0
    return (x & -x).bit_length()-1

def tau(n):
    return prod(int(e)+1 for e in factorint(n).values())

def d(a,k,j):
    return (1 << v2(j+(1<<a)-k)) * (j >> v2(j))

exact=0
for t in range(3,8):
    a=1<<t; k=2*a
    for j in range(1,3001):
        z=2*tau(d(a,k,j))
        assert z <= j+2 and (j<=k or z<=j)
        if j==k: assert z==k+2
        exact+=1
squares=0
for t in range(3,100):
    for h in range(1,100):
        assert (t+2+h)**2 <= (1<<(2*t-2))*((1<<h)+1)
        squares+=1
logs=0
for b in range(8,1000):
    assert (b+3)**2 <= 1<<b
    logs+=1
examples=[]
for t in (3,4):
    a=1<<t; k=2*a; E=a+4; M=(1<<E)*45045
    qs=[]; q=k+1
    for _ in range(t+2):
        q=int(nextprime(q)); qs.append(q)
    mods=[1<<(E-a),45045]+qs
    residues=[-1, -k*pow(1<<a,-1,45045)]+[pow(1<<a,-1,q) for q in qs]
    base,step=map(int,crt(mods,residues)); assert gcd(base,step)==1
    p=base
    while not isprime(p): p+=step
    n=(1<<a)*p+k; r=n-k; j=k+1
    assert n%360360==0 and (n-(k-(1<<a)))%(1<<E)==0
    assert tau(r)==k+2 and all((n-j)%q==0 for q in qs) and 2**len(qs)>j+2
    assert all(2*tau(gcd(n-i,M))<=i+2 for i in range(1,3001))
    examples.append(dict(t=t,a=a,k=k,M=M,p=p,n=n,forced_primes=qs,earlier_shift=j,earlier_factorization={str(q):int(e) for q,e in factorint(n-j).items()},earlier_tau=tau(n-j)))
print(json.dumps(dict(exact_budget_checks=exact,square_checks=squares,log_checks=logs,examples=examples),sort_keys=True))
