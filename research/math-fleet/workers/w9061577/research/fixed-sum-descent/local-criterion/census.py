"""Classify locally admissible midpoints with an exact cubic-algebra Frobenius test."""
import argparse
import json
from math import isqrt

def has_root(p, target):
    """Norm of x^p-x in F_p[x]/(x^3-x-N); no unreduced floating data."""
    n = target % p

    def multiply(u, v):
        a,b,c = u
        d,e,f = v
        high = b*f+c*e
        return ((a*d+n*high)%p,
                (a*e+b*d+high+n*c*f)%p,
                (a*f+b*e+c*d+c*f)%p)

    a, b = (0,1,0), (1,0,0)
    k = p
    while k:
        if k%2:
            b = multiply(a,b)
        a = multiply(a,a)
        k //= 2
    x,y,z = b
    y -= 1
    v = x+z
    w = y+n*z
    determinant = x*(v*v-y*w)-n*z*(y*v-z*w)+n*y*(y*y-z*v)
    return determinant%p==0


def census(bound, n=8782):
    target = 24*n
    composite = bytearray(bound+1)
    blocked = bytearray(bound+1)
    total_primes = 0
    inert = []
    for p in range(2,bound+1):
        if composite[p]:
            continue
        total_primes += 1
        if p<=isqrt(bound):
            composite[p*p::p] = b'\x01'*((bound-p*p)//p+1)
        ok = has_root(p, target)
        if p<=2000:
            assert ok==any((t**3-t-target)%p==0 for t in range(p))
        if not ok:
            inert.append(p)
            blocked[p::p] = b'\x01'*(bound//p)
    cuts = sorted({64,256,288,320,384,1000,10000,100000,1000000,bound})
    return dict(bound=bound,n=n, primes=total_primes, inert=len(inert), firstInert=inert[:15],
                checkpoints={n:n-sum(blocked[:n+1]) for n in cuts if n<=bound})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound',type=int,default=1000000)
    parser.add_argument('--n',type=int,default=8782)
    args=parser.parse_args()
    if args.bound<1: parser.error('positive bound required')
    print(json.dumps(census(args.bound,args.n),indent=2))
