"""Exact finite samples for chart-fiber coverage; no symbolic algebra packages."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import hashlib
import json


def tetrahedral(p):
    """The complete split and (1,3) fibers of x(x+8)^3/(x-1)^3."""
    bins = defaultdict(list)
    # The projective sites 1 and infinity are both poles; the pole at 1 is triple.
    for x in range(p):
        if x != 1:
            t = x*pow(x+8,3,p)*pow(pow(x-1,3,p),-1,p) % p
            bins[t].append(x)
    clean = {t:v for t,v in bins.items() if t not in (0,64 % p)}
    split = {t:v for t,v in clean.items() if len(v)==4}
    one = [(t,v[0]) for t,v in sorted(clean.items()) if len(v)==1]
    assert one
    return split,one[0]


def invert_at_root(coeffs, x0, p):
    # z^4 f(x0+1/z), with coefficients in increasing powers of z.
    out = [0]*5
    for i,c in enumerate(coeffs):
        for j in range(i+1):
            out[4-j] += c*comb(i,j)*pow(x0,i-j,p)
    return [c % p for c in out]


def factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n>1:
        yield n


def ordinary_bose_example(p):
    split,(t0,x0) = tetrahedral(p)
    a = [0,512,192,24,1]
    b = [-1,3,-3,1,0]
    num = invert_at_root(b,x0,p)
    den = invert_at_root([a[i]-t0*b[i] for i in range(5)],x0,p)
    assert num[4] and den[3] and not den[4]
    num = [c*pow(num[4],-1,p)%p for c in num]
    den = [c*pow(den[3],-1,p)%p for c in den[:4]]
    assert all(sum(c*pow(x,i,p) for i,c in enumerate(den))%p for x in range(p))
    one = (1,0,0)
    zero = (0,0,0)

    def mul(x,y):
        out=[0]*5
        for i,xi in enumerate(x):
            for j,yj in enumerate(y):
                out[i+j] += xi*yj
        for i in (4,3):
            for j in range(3):
                out[i-3+j] -= den[j]*out[i]
        return tuple(c%p for c in out[:3])

    def power(x,k):
        out=one
        while k:
            if k&1:
                out=mul(out,x)
            x=mul(x,x)
            k//=2
        return out

    theta=(0,1,0)
    target=zero
    for c in reversed(num):
        val=mul(target,theta)
        target=((val[0]+c)%p,val[1],val[2])
    n=p**3-1
    prime_factors=tuple(factors(n))
    base=next((c,1,0) for c in range(p)
              if all(power((c,1,0),n//d)!=one for d in prime_factors))
    assert power(base,n)==one
    # Only log the required field elements.
    required={((-x)%p,1,0) for x in range(p)}|{target}
    logs={}
    g=one
    for i in range(n):
        if g in required:
            logs[g]=i
        g=mul(g,base)
    assert g==one and len(logs)==len(required)
    sites=[logs[((-x)%p,1,0)] for x in range(p)]
    expected=logs[target]+4*n
    visited=set()
    for t, xs in split.items():
        ys=[pow((x-x0)%p,-1,p) for x in xs]
        assert len(set(ys))==4 and not (set(ys)&visited)
        visited.update(ys)
        old=sum(sites[y] for y in ys)
        assert old%n == logs[target]
        sites[ys[0]]+=expected-old
        assert sum(sites[y] for y in ys)==expected
    sums=[sum(t) for t in combinations_with_replacement(sites,3)]
    assert len(sums)==len(set(sums))
    assert max(sites)<5*n
    return dict(p=p, primitive_log_base=list(base), cubic_modulus=den,
                monic_numerator=num, singleton_pole_parameter=[t0,x0],
                ordinary_quartic_target=expected, covered=len(visited),
                ordinary_triples=len(sums), diameter=max(sites)-min(sites))


def moment_sample(p):
    even=defaultdict(list)
    central=defaultdict(list)
    for x in range(p):
        even[(x**4+x*x)%p].append(x)
        central[pow(x,4,p)].append(x)
    return dict(p=p,central_covered=sum(4 for v in central.values() if len(v)==4),
                off_central_covered=sum(4 for v in even.values() if len(v)==4))


if __name__=='__main__':
    primes=[31,37,43,61,73,97,127,307,1009,1201,3001,10009,30013]
    result={'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'tetrahedral':[], 'integer':[], 'moments':[]}
    for p in primes:
        assert list(factors(p))==[p]
        split,root=tetrahedral(p)
        covered=4*len(split)
        # A_4's Galois closure is another projective line (signature 3,3,2).
        # Rational points lost to branch fibers in the closure are bounded.
        assert abs(3*covered-(p+1))<=36
        result['tetrahedral'].append(dict(p=p,covered=covered,split=len(split),
                                          unramified_singleton=root))
        if p<=97:
            result['integer'].append(ordinary_bose_example(p))
        if p%4==1:
            result['moments'].append(moment_sample(p))
    print(json.dumps(result,indent=2))
