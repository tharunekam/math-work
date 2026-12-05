"""Bound and determine every triangular preimage of given triangular digit outputs."""
from functools import lru_cache
from math import isqrt
import json
import sys

BOUND = 10**20
# The modulus is only an exponent modulus. We need a necessary filter at each test.
FACTORS = [6,10,6,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
SMALL = 8


def primes_to(n):
    sieve = bytearray(b'\1')*(n+1)
    sieve[:2] = b'\0\0'
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]


PRIMES = primes_to(120000)
MODS = sorted([p for p in PRIMES if p not in (2,5)] + [p*p for p in PRIMES if 3<=p<110 and p!=5]+[27,81,243,729])
SET_PRIMES = set(PRIMES)


@lru_cache(maxsize=None)
def moduli(m):
    # For modulus p divisible by 3, the denominator of the repunit needs to be retained.
    return [p for p in MODS if pow(10,m,9*p if p%3==0 else p)==1]


@lru_cache(maxsize=128)
def square_residues(m):
    return {z*z%m for z in range(m)}


def square_mod(a,p):
    if p>1000 and p in SET_PRIMES:
        return a%p==0 or pow(a,(p-1)//2,p)==1
    return a%p in square_residues(p)


def paths(y):
    wl=str(y)
    states=[(b,b,0) for b in range(1,10)]
    for digit in map(int,wl):
        states=[(b,end,10*s+end) for b,a,s in states for end in sorted({a+digit,a-digit}) if 0<=end<10]
    return sorted((b,s) for b,_,s in states)


def exact(b,s,ell,h):
    x=b*((10**h-1)//9)*10**ell+s
    root=isqrt(8*x+1)
    if root*root!=8*x+1: return None
    return [(root-1)//2,x]


def run_row(j,b,s,ell,bound=BOUND):
    # Prefix lengths 1 through SMALL are checked directly. For the rest 5^6 divides 10^(h+ell).
    hits=[]
    for h in range(1,SMALL+1):
        sol=exact(b,s,ell,h)
        if sol is not None: hits.append((h,sol))
    first={'b':b,'suffix':s,'small_hits':hits}
    c=72*s-8*b*10**ell+9
    if not square_mod(c,5**6):
        return dict(first,method='five')
    choices=[0]
    m=1
    trace=[]
    for f in FACTORS:
        advanced=m*f
        new=[u+k*m for u in choices for k in range(f)]
        tests=[]
        for p in moduli(advanced):
            if p%3==0:
                a=8*b*pow(10,ell,p)
                surviving=[u for u in new if square_mod(a*((pow(10,u,9*p)-1)//9)+8*s+1,p)]
            else:
                a=8*b*pow(10,ell,p)
                surviving=[u for u in new if square_mod(a*pow(10,u,p)+c,p)]
            if len(surviving)<len(new):
                tests.append(p)
            new=surviving
            if not new: break
            # All nonnegative representatives below the global bound now have known size.
            if advanced>bound and all(u<=SMALL or u>bound for u in new): break
        trace.append([f,tests,len(new)])
        m,choices=advanced,new
        if not choices or m>bound and all(u<=SMALL or u>bound for u in choices):
            return dict(first,method='modular',trace=trace,residues=[str(u) for u in sorted(choices)])
    return dict(first,method='unresolved',trace=trace,residues=[str(u) for u in sorted(choices)])


def exponent_bound(j):
    # The published integral Mordell-point estimate gives h < 5*x*log(x)^2.
    x=304819200*(80*(j*(j+1)//2)+63)
    ell=1
    while 8**ell <= x*3**ell: ell+=1
    bound=10**20
    while bound <= 5*x*ell*ell: bound*=10
    return bound


def report(indices):
    bound=exponent_bound(max(indices))
    rows=[]
    for j in indices:
        y=j*(j+1)//2
        if y==0: raise ValueError('zero output requires a separate repdigit analysis')
        ell=len(str(y))
        per=[run_row(j,b,s,ell,bound) for b,s in paths(y)]
        rows.append({'j':j,'y':y,'rows':per})
        print(j,len(per),sum(r['method']=='unresolved' for r in per),sum(len(r['small_hits']) for r in per),file=sys.stderr,flush=True)
    return {'indices':[min(indices),max(indices)],'exponent_upper_bound':str(bound),'small_max':SMALL,'rows':rows}

if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:3])
    print(json.dumps(report(range(lo,hi+1)),separators=(',',':')))
