"""Check primitive trace norm classification and genuine signed congruence witnesses."""
from hashlib import sha256
from math import gcd, isqrt
from functools import reduce
import json
import sys

I=(1,0,0,1)
S=(0,-1,1,0)
B=(10,3,3,1)

def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def power(x,k):
    y=I
    while k:
        if k%2: y=mul(y,x)
        x=mul(x,x)
        k//=2
    return y

def det(x):
    a,b,c,d=x
    return a*d-b*c

def classify(n):
    if n%2==0 or n%(13**2)==0: return False
    p=3
    while p*p<=n:
        if n%p==0:
            if p!=13 and pow(13,(p-1)//2,p)!=1: return False
            while n%p==0: n//=p
        p+=2
    return n in (1,13) or pow(13,(n-1)//2,n)==1

def primitive_norms(bound):
    # Multiply by a norm-minus-one unit to bring the expanding embedding
    # between sqrt(m) and theta*sqrt(m); both coefficients are then <2 sqrt(m).
    limit=2*(isqrt(bound)+1)
    values={}
    for u in range(-limit,limit+1):
        for v in range(-limit,limit+1):
            m=(u+3*v)*u-v*v
            if m<=0 or m>bound or gcd(u,v)!=1: continue
            old=values.get(m)
            if old is None or abs(u)+abs(v)<abs(old[0])+abs(old[1]):
                values[m]=(u,v)
    return values

def signed_witness(m,uv,j):
    u,v=uv
    Z=(u+3*v,v,v,u)
    W=(0,-1,1,m)
    H=power(B,j)
    X=mul(mul(Z,H),W)
    pnum=mul(mul(Z,W),Z)
    assert det(Z)==m and mul(B,Z)==mul(Z,B)
    assert all(x%m==0 for x in pnum)
    P=tuple(x//m for x in pnum)
    assert det(P)==1 and reduce(gcd,X)==1
    numerator=mul(X,X)
    assert all(x%m==0 for x in numerator)
    A=tuple(-x//m for x in numerator)
    assert A==tuple(-x for x in mul(mul(mul(H,P),H),W)) and det(A)==1
    assert (X[0]+X[3])%m==0
    d=(X[0]+X[3])//m
    assert A==tuple(e-d*x for e,x in zip(I,X))
    if abs(d)>2:
        assert reduce(gcd,(a-e for a,e in zip(A,I)))==abs(d)
        assert all((a-e)%abs(d)==0 for a,e in zip(A,I))
    return abs(d)

def main(bound):
    values=primitive_norms(bound)
    assert all((m in values)==classify(m) for m in range(1,bound+1))
    checks=0
    largest=0
    digest=sha256()
    for m,uv in sorted(values.items()):
        for j in (1,2,5,9):
            n=signed_witness(m,uv,j)
            checks+=1
            largest=max(largest,n)
            digest.update(f"{m},{uv[0]},{uv[1]},{j},{n}\n".encode())
    print(json.dumps(dict(bound=bound,admissible=len(values),forbidden=bound-len(values),
        exact_construction_checks=checks,largest_modulus=largest,ordered_witness_sha256=digest.hexdigest()),indent=2))

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 10000)
