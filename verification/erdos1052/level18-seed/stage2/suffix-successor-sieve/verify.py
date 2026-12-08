from functools import lru_cache
from itertools import count
from math import isqrt
M=3*2**21
C=3*2**19
P=34359738370
P_SEARCH=786432000000002
LIMIT=5000
primes=[p for p in range(2,LIMIT+1) if all(p%d for d in range(2,isqrt(p)+1))]
# The binary component already supplies 5, and 5+1 supplies 3.
# These cannot be children of any further ordinary component.
bad=[3,5]
for p in primes:
    if p in (2,3,5,53): continue
    if any((p+1)%d==0 for d in bad) or any((p+1)%(d*d)==0 for d in primes if d not in (2,53) and d*d<=p+1):
        bad.append(p)
forbidden=bad+[53]
squares=[p*p for p in primes if p not in (2,53) and p not in bad]
def good(c):
    return all(c%p for p in forbidden) and all(c%d for d in squares)
# All c are odd and 1 mod 4. All their ordinary prime factors are 1 mod 3.
# In particular every exponent s is even, including s=0.
base=next(c for c in range(1029,100000,4) if c%3==1 and good(c))
B=2*base-1
@lru_cache(None)
def Bprod(r):
    out=1
    for c in count(base,12):
        if r==0:return out
        if good(c):
            out*=2*c-1
            r-=1
print('sieve limit',LIMIT,'forbidden primes',len(forbidden),'square moduli',len(squares),'min c',base,'B',B)
@lru_cache(None)
def log_loss(x):
    k=0
    while 53**(k+2)<=x:k+=1
    assert 53**(k+1)<=x<53**(k+2)
    return k
@lru_cache(None)
def residues(b):
    return tuple((p,pow(53,b,p)) for p in primes if p not in (2,3,53))
@lru_cache(None)
def cofactor(b):
    assert b%2==0
    c=pow(53,-b,C)
    while c<base or not good(c) or any((2*c*z-1)%p==0 for p,z in residues(b)):c+=C
    assert c*pow(53,b,C)%C==1
    return c
@lru_cache(None)
def loss(r,b):
    eps=(-1)**r
    h=((2+3*2**20-eps)*pow(53,-b,M))%M
    assert h>0 and h%2==1
    while any((h*z+eps)%p==0 for p,z in residues(b)):h+=M
    x=(53*h-1)*(2*cofactor(b)-1)*Bprod(r-1)
    assert x>=52*B**r
    return log_loss(max(x,52*Bprod(r)))
def bound(m,D,t,p):
    U=D
    if t==0:return U
    cap=(53**D+1)//(2*p*Bprod(t-1))
    for r in range(t,0,-1):
        b=min(m//3,U-log_loss(52*Bprod(r)))
        b-=b%2
        while b>0 and (2*cofactor(b)-1>cap or b+loss(r,b)>U):b-=2
        if b<=0:return None
        U+=b
    return U
def test(m,D,p):
    assert pow(53,m,2**21)==1+2**20 and pow(53,m,3)==1
    rows=[]
    for t in count():
        if 2*p*Bprod(t)>53**D+1:break
        u=bound(m,D,t,p)
        if u is not None:rows.append((u,t))
    maxU,at=max(rows)
    print(f'm={m} D<={D} P={p} tmax={t-1} maxU={maxU} at={at} excluded={maxU<m}',flush=True)
    return maxU<m
for m,p,start in [(262144,P,38),(786432,P,42),(262144,P_SEARCH,40),(786432,P_SEARCH,44)]:
    D=start
    assert test(m,D,p)
    while test(m,D+2,p):D+=2
    print('necessary deficit >=',D+2,flush=True)
