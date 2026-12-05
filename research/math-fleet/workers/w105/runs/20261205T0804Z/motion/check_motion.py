"""Check whether an exact Sun representation occurs near the two greedy square roots."""
import argparse
import json
from math import isqrt


def powers(base, bound):
    x = 1
    while x <= bound:
        yield x
        x *= base


def represented_example(r):
    if r < 9 or r % 4 != 2:
        raise ValueError('R must be at least 9 and congruent to 2 modulo 4')
    free = 3*r*r + 4*r + 1, 4*r*r - 3*r
    n = 2 + sum(z*z for z in free)
    x = isqrt(n-2)
    y = isqrt(n-2-x*x)
    assert n == 25*r**4 + 31*r*r + 8*r + 3 and n % 8 == 7
    assert (x, y) == (5*r*r+3, r+3)
    return n, free, x, y


def near(r, radius):
    n, free, x, y = represented_example(r)
    lo_y, hi_y = max(0, y-radius), y+radius
    lo_x, hi_x = max(0, x-radius), x+radius
    offsets = {u*a + v*b for a in powers(9, n) for b in powers(25,n)
               for u,v in ((1,1),(4,1),(1,4)) if u*a+v*b <= n}
    tested = 0
    for offset in sorted(offsets):
        residual = n-offset
        if residual < lo_y**2:
            continue
        # Exact integer square-root bounds for both sides of the permitted y interval.
        low = max(lo_x, 1+isqrt(residual-hi_y**2-1) if residual > hi_y**2 else 0)
        high = min(hi_x, isqrt(residual-lo_y**2))
        for rx in range(low, high+1):
            tested += 1
            ry = isqrt(residual-rx**2)
            if ry*ry == residual-rx**2:
                return {'r':r,'n':n,'radius':radius,'nearby':[offset,rx,ry]}
    return {'r':r, 'n':n, 'greedy_centers':[x,y], 'radius':radius,
            'known_representation':[1,1,*free], 'eligible_offsets':len(offsets),
            'square_root_pairs_tested':tested, 'nearby':None}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('r', type=int)
    cli.add_argument('radius', type=int)
    args = cli.parse_args()
    if args.radius < 0:
        cli.error('the radius must be nonnegative')
    print(json.dumps(near(args.r, args.radius), indent=2))
