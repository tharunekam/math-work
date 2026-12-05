"""Independent rational chord arithmetic and exhaustive finite-field halving checks."""
from fractions import Fraction
from math import gcd, isqrt
import json
from pathlib import Path
from sympy import divisors, integer_nthroot, isprime

ROOT = Path(__file__).resolve().parent


def point_on_weierstrass(e, triple):
    x, y, z = triple
    assert x**3 + y**3 == e*z**3
    return Fraction(12*e*z,x+y), Fraction(36*e*(x-y),x+y)


def rational_add(a,b):
    if a is None or b is None:
        return a or b
    x,y = a
    u,v = b
    if x == u and y == -v:
        return None
    slope = 3*x*x/(2*y) if a==b else (y-v)/(x-u)
    xx = slope**2 - x - u
    return xx, slope*(x-xx)-y


def independent_points(e, bound):
    pts = set()
    for z in range(1,bound+1):
        n=e*z**3
        for s0 in divisors(n):
            s=int(s0)
            # xy=(s^3-n)/(3s); x is a root of X²-sX+xy.
            xy,rem=divmod(s**3-n,3*s)
            disc=s*s-4*xy
            if rem or disc<0:
                continue
            d=isqrt(disc)
            if d*d != disc or (s-d)%2:
                continue
            x,y=(s+d)//2,(s-d)//2
            if gcd(gcd(x,y),z)==1:
                pts.add((x,y,z))
    return pts


def main():
    src=json.loads((ROOT/'points.json').read_text())
    audited=[]
    for r in src['twists']:
        e=r['twist']
        triples=set(map(tuple,r['points']))
        assert independent_points(e,src['denominator_at_most'])==triples
        w=r['rank_three']
        if not w:
            continue
        assert not integer_nthroot(432*e**2,3)[1]
        basis=list(map(lambda t:point_on_weierstrass(e,t),w['basis']))
        c=-432*e**2
        for mask,p in enumerate(w['primes_by_nonempty_bitmask'],1):
            assert isprime(p) and (6*e)%p
            total=None
            for i, P in enumerate(basis):
                if mask & (1<<i):
                    total=rational_add(total,P)
            assert total is not None
            x,y=total
            assert y*y==x**3+c and x.denominator%p
            u=x.numerator*pow(x.denominator,-1,p)%p
            for h in range(p):
                rhs=(h**3+c)%p
                if rhs and pow(rhs,(p-1)//2,p)==1:
                    assert (h**4-8*c*h-4*u*rhs)%p != 0
        audited.append(e)
    print(json.dumps({'twists':len(src['twists']),'bounded_points':sum(len(t['points']) for t in src['twists']),
        'verified_rank_at_least_three':audited,'nondivisibility_checks':7*len(audited)},indent=2))


if __name__=='__main__':
    main()
