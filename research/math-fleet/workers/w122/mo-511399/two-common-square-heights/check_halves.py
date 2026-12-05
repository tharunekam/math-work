"""Independently check each proposed half with the monic duplication formula."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

from halves import half_coords
from paired import pair

checks = 0
for u,v in combinations(range(1,13),2):
    _,_,neighbors = pair((u,v,7500))
    for source in combinations(neighbors,3):
        g = gcd(*source)
        key = tuple(a//g for a in source)
        A = prod(key)
        B = sum(i*j for i,j in combinations(key,2))
        C = sum(key)
        points = [(t,tuple(isqrt(1+y*t) for y in key)) for t in (0,u*g,v*g)]
        for p,q in combinations(points,2):
            yp,yq = prod(p[1]),prod(q[1])
            expected = [Fraction(sign*yq-yp,q[0]-p[0])**2-B-A*(p[0]+q[0])
                        for sign in (1,-1)]
            vals = list(half_coords(key,p,q))
            for i,(N,D) in enumerate(vals):
                X = Fraction(A*N,D)
                F = X**3+B*X**2+A*C*X+A*A
                assert F > 0
                assert isqrt(F.numerator)**2 == F.numerator
                assert isqrt(F.denominator)**2 == F.denominator
                doubleX = (3*X**2+2*B*X+A*C)**2/(4*F)-B-2*X
                assert doubleX == expected[i//4]
                checks += 1
print('Exact rational ordinate and duplication checks:', checks)
