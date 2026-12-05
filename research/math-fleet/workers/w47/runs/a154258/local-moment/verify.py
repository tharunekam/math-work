"""Recount every periodic index pair and bound the logarithmic coefficient by rational arithmetic."""
import argparse
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

def log_phi_interval():
    scale=10**24
    root=isqrt(5*scale**2)
    def ratio(x):
        return (x-1)/(x+1)
    yl=ratio((1+Fraction(root,scale))/2)
    yh=ratio((1+Fraction(root+1,scale))/2)
    k=15
    lo=2*sum(yl**(2*i+1)/(2*i+1) for i in range(k))
    hi=2*sum(yh**(2*i+1)/(2*i+1) for i in range(k))
    hi+=2*yh**(2*k+1)/((2*k+1)*(1-yh**2))
    return lo,hi

def verify(record,cert):
    @cache
    def prime(p):
        if p<=200000:
            assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
            return
        rows=cert[str(p)]
        assert len({v['prime'] for v in rows})==len(rows)
        assert prod(v['prime']**v['exponent'] for v in rows)==p-1
        for v in rows:
            q,e,a=v['prime'],v['exponent'],v['base']
            assert 2<=q<p and e>0
            prime(q)
            assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
    ps=record["primes"]
    for p in ps:prime(p)
    M=prod(ps);r=record['residue'];T=record['period']
    assert len(ps)==len(set(ps)) and M==record["modulus"] and 0<=r<M
    assert [r%p for p in ps]==record['residues'] and r%2==record['parity']
    a,b=0,1
    fib=[]
    for i in range(T):
        fib.append(a)
        a,b=b,(a+b)%M
    assert (a,b)==(0,1)
    sq=[y*y%M for y in fib]
    C=sum(1 for x in fib for y in sq if (x%2 or y%2) and gcd(r-x-y,M)==1)
    assert C==record['C']
    rational=Fraction(M*C,2*T*T*prod(p-1 for p in ps))
    assert rational==Fraction(*record['rational_factor'])
    lo,hi=log_phi_interval()
    lower,upper=rational/hi**2,rational/lo**2
    resolution=10**9
    floor=lower.numerator*resolution//lower.denominator
    ceil=(upper.numerator*resolution+upper.denominator-1)//upper.denominator
    assert ceil<resolution
    return dict(parity=r%2,count=C,total_pairs=T*T,modulus=str(M),residue=str(r),
                weight=str(rational),coefficient_lower=floor,coefficient_upper=ceil,
                denominator=resolution,verified_prime_nodes=prime.cache_info().currsize)

if __name__=="__main__":
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument("cert",type=Path);opts.add_argument("records",type=Path,nargs="+")
    a=opts.parse_args()
    cert=json.loads(a.cert.read_text())
    print(json.dumps([verify(json.loads(path.read_text()),cert) for path in a.records],indent=2))
