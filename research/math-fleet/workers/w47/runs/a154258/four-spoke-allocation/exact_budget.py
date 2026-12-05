from math import prod
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
import sympy as sp

def fib(n,m=None):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a); d=a*a+b*b
        if m: c%=m; d%=m
        a,b=(c,d) if bit=='0' else (d,c+d)
        if m:b%=m
    return a,b

def luc(n,m=None):
    a,b=fib(n,m); return (2*b-a) if m is None else (2*b-a)%m

def subsets(qs):
    for i in range(len(qs)+1):yield from combinations(qs,i)

@lru_cache(None)
def budget(qs,K=1000):
    D=prod(qs)
    num=den=1
    for S in subsets(qs):
        v=luc(3*prod(S))
        if (len(qs)-len(S))%2:den*=v
        else:num*=v
    N,r=divmod(num,den);assert not r
    found=[]; R=N
    # Every exact-support prime is +/-1 mod 2D. Check all candidates through (2K+1)D.
    for j in range(1,K+1):
        for p in (2*j*D-1,2*j*D+1):
            if luc(3*D,p)==0 and sp.isprime(p) and R%p==0:
                found.append(p)
                while R%p==0:R//=p
    P=2*(K+1)*D-1
    # integer-only maximum possible number of further distinct prime factors
    lo,hi=0,R.bit_length()//(P.bit_length()-1)+1
    while lo<hi:
        k=(lo+hi+1)//2
        if P**k<=R:lo=k
        else:hi=k-1
    # count every discovered divisor, even if not exact period, for sound upper bound
    return len(found)+lo,found,lo,N.bit_length(),R.bit_length()

def check(qs,K):
    rows={S:budget(S,K) for S in subsets(qs) if S}
    total=sum((Q(r[0],prod(S)) for S,r in rows.items()),Q(0))
    print(qs,'budget',total,float(total),flush=True)
    for S,r in rows.items():print(S,r,flush=True)
    return total
if __name__=='__main__':
    for qs in [(7,11,13,17),(11,13,17,19),(19,23,29,31),(7,23,29,31)]:check(qs,1000)
