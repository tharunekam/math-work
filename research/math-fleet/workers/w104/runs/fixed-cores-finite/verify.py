"""Recheck direct witnesses and the exact disposition of every residual (n,d)."""
from collections import Counter
from functools import cache
from math import gcd
import gzip
import json
from pathlib import Path
import sys

def prime_divisors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%j for j in range(2,int(p**.5)+1))]

def poly_rem(a,b):
    while a.bit_length() >= b.bit_length(): a ^= b<<(a.bit_length()-b.bit_length())
    return a

def poly_gcd(a,b):
    while b: a,b=b,poly_rem(a,b)
    return a

def mul(a,b,mod):
    r=0
    for j in range(b.bit_length()):
        if (b>>j)&1: r^=a<<j
    return poly_rem(r,mod)

def power(a,k,p):
    r=1
    for bit in bin(k)[2:]:
        r=mul(r,r,p)
        if bit=='1': r=mul(r,a,p)
    return r

@cache
def check_mod(n,low):
    p=(1<<n)|low
    assert low<1<<n and p.bit_length()==n+1
    reduced={n//r for r in prime_divisors(n)}
    x=2
    for i in range(1,n+1):
        x=mul(x,x,p)
        if i in reduced: assert poly_gcd(x^2,p)==1
    assert x==2
    return p

def named(n,d):
    M=2**n-1
    def rot(e):
        return {2**j*e%M for j in range(n)}
    if d in rot(M-1):return 'inverse'
    terms=[]
    if n%4==2:
        for s in range(1,n):
            if gcd(s,n)==2:
                terms.extend([('Gold '+str(s),2**s+1),('Kasami '+str(s),2**(2*s)-2**s+1)])
    elif n%8==4:
        k=n//4
        terms.append(('Bracken '+str(k),2**(2*k)+2**k+1))
    for name,k in terms:
        if d in rot(k):return name
        if d in rot(pow(k,-1,M)):return 'inverse '+name
    return None

def verify(path,marked):
    data=gzip.decompress(path.read_bytes()).decode() if path.suffix=='.gz' else path.read_text()
    rows=set()
    for line in data.splitlines():
        n,d,low,b,*pts,trial=line.split()
        n,d,low=int(n),int(d),int(low)
        b=int(b,16)
        points=[int(x,16) for x in pts]
        assert (n,d) not in rows and len(set(points))==len(points)==6
        p=check_mod(n,low)
        assert all(0<=x<2**n for x in points)
        assert all(power(x,d,p)^power(x^1,d,p)==b for x in points)
        assert gcd(d,2**n-1)==1
        rows.add((n,d))
    expected=set()
    classes=Counter()
    named_pairs=[]
    for d in marked:
        size=d-3
        n=12
        while 2**(n//2)<2*size**2*(size-2)+9:
            if gcd(d,2**n-1)!=1:classes['nonunit']+=1
            elif (label:=named(n,d)):
                classes['standard']+=1
                named_pairs.append(dict(n=n,d=d,family=label))
            else:expected.add((n,d))
            n+=2
    assert rows==expected,sorted(expected^rows)[:30]
    classes['six_input_witnesses']=len(rows)
    return {'cores':len(marked),'min_core':min(marked),'max_core':max(marked),'finite_cases':dict(classes),
            'standard_pairs':named_pairs,'max_finite_n':max(n for n,d in rows),'verified':True}

if __name__=='__main__':
    path=Path(sys.argv[1])
    upper=int(sys.argv[2])
    exempt=set(map(int,sys.argv[3:]))
    marked=[d for d in range(7,upper+1,2) if d%3 and d not in exempt]
    print(json.dumps(verify(path,marked),sort_keys=True,indent=2))
