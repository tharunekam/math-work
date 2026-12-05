"""Independent pointwise modular replay of every one- and two-loop obstruction."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, isqrt
from collections import Counter
from cycle_structure import decompose
from loop_sieve import single_loop_families
from two_loop_sieve import parameters
from sympy import primerange


def cover(coeffs, widths, scale, modulus):
    den=lcm(*(x.denominator for x in coeffs))
    raw=tuple(int(scale*den**2*x) for x in coeffs)
    missing=set(product(range(modulus),repeat=len(widths)))
    primes_used=[]
    for prime in primerange(3,1001):
        p=int(prime)
        if p==5 or any(pow(10,width*modulus,p)!=1 for width in widths):
            continue
        coef=list(raw); parity=0
        while all(x%p==0 for x in coef):
            coef=[x//p for x in coef];parity^=1
        tables=[[pow(10,-width*i,p) for i in range(modulus)] for width in widths]
        ok=set()
        for ks in missing:
            residue=coef[0]; term=1
            for c,table,k in zip(coef[1:],tables,ks):
                term=term*table[k]%p;residue+=c*term
            residue%=p
            if residue==0 or (not parity and pow(residue,(p-1)//2,p)==1):
                ok.add(ks)
        if len(ok)<len(missing):
            primes_used.append(p)
        missing=ok
        if not missing:return primes_used
    raise AssertionError((coeffs,widths,scale,sorted(missing)[:2]))


def main():
    counts=Counter()
    used=set()
    for d in range(2,101):
        for n in range(1,d):
            if gcd(n,d)!=1 or 70*n*n>33*d*d:continue
            r=F(n*n,d*d)
            kind,loops=decompose(r)
            if kind!='simple-cycle-rays' or not loops:continue
            terms=set(parameters(r))
            if loops==1:
                others=set(single_loop_families(r))
                normalized={('fixed',c[0]) if not w else ('moving',*c,w[0]) for c,w in terms}
                assert normalized==others
            for c,w in terms:
                for scale in (2,20):
                    if not w:
                        x=c[0]*scale
                        assert isqrt(x.numerator)**2!=x.numerator or isqrt(x.denominator)**2!=x.denominator
                    else:
                        primes=cover(c,w,scale,60 if len(w)==2 else 2520)
                        used.update(primes)
                    counts[len(w)]+=1
    print('Scaled endpoint templates certified by number of free exponents:',dict(sorted(counts.items())))
    print('Distinct moduli furnishing a strict elimination:',len(used))
    print('Largest prime used:',max(used))


if __name__=='__main__':
    import sys
    sys.setrecursionlimit(200000)
    main()
