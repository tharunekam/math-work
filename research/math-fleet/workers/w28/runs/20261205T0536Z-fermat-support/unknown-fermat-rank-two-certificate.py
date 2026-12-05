"""Uniform rank-two interval audit for an unknown Fermat prime > 65537.
Python 3, standard library. The numeric argument sets the largest smaller prime.
"""
from fractions import Fraction
from math import isqrt
import sys

FMIN = 2**128 + 1
assert 641 * 6700417 == 2**32+1
assert 274177 * 67280421310721 == 2**64+1

def primes_up_to(n):
    flags = bytearray([1]) * (n+1)
    flags[:2] = bytes(2)
    for q in range(2, isqrt(n)+1):
        if flags[q]:
            flags[q*q::q] = bytes((n-q*q)//q+1)
    return [i for i in range(2,n+1) if flags[i]]

SMALL_PRIMES = primes_up_to(1000)

def ceiling(x):
    return -((-x.numerator)//x.denominator)

def excludes(r, precise):
    # Interior box 1 <= a <= height, 0 <= j <= len(powers)-1.
    height, limit, scale = ((200, 2**170, 10**80) if precise else (44,2**39,10**19))
    powers = [1]
    while powers[-1] * r < 2**height:
        powers.append(powers[-1]*r)
    mixed = Fraction(r, (r-1)*(FMIN-1))
    tail = Fraction(r, r-1)*(Fraction(1,2**height)+Fraction(1,powers[-1]*r))
    remaining = ceiling(scale*(tail+mixed))
    finite = []
    for j,power in enumerate(powers):
        for a in range(1,height+1):
            if j==0 and a & (a-1):
                continue
            p = 1+(1<<a)*power
            if p in (3,r):
                continue
            if any(p>q and p%q==0 for q in SMALL_PRIMES):
                continue
            if precise and (pow(2,p-1,p)!=1 or pow(3,p-1,p)!=1):
                continue
            if p>limit:
                remaining += (scale+p-1)//p
            else:
                finite.append(p)
    finite.sort()
    assert len(finite)==len(set(finite))
    mass = [remaining]*(len(finite)+1)
    for i in reversed(range(len(finite))):
        mass[i] = mass[i+1] + (scale+finite[i]-1)//finite[i]
    min_m = (8*r*FMIN+1)//3
    states = [(0,1,1)]
    nodes = 0
    while states:
        i,A,D = states.pop()
        nodes += 1
        if 4*A<=3*D or 4*min_m*A*(scale-mass[i])>(3*min_m+1)*D*scale:
            continue
        if i==len(finite):
            return False,nodes
        p = finite[i]
        states.extend(((i+1,A,D),(i+1,A*(p-1),D*p)))
    return True,nodes

def main():
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 2**20
    bases = [p for p in primes_up_to(limit) if p>=5]
    survivors=[]
    totals=[0,0]
    final=[]
    for r in bases:
        ok,nodes = excludes(r, False)
        totals[0] += nodes
        if not ok:
            survivors.append(r)
            ok,nodes = excludes(r, True)
            totals[1] += nodes
            if not ok:final.append(r)
    print("limit",limit,"bases",len(bases),"second pass",len(survivors),"final",final,"nodes",totals,flush=True)
    if limit==2**20:
        assert not final and (len(bases),len(survivors),totals)==(82023,73,[935863,1133])
    if limit==10000:
        assert not final and len(bases)==1227
        print("coarse survivors",survivors)

if __name__=="__main__":
    main()
