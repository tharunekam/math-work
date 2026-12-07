"""Verify rational rank >= 2 on each of the seven quotient Jacobians of the minimal strip."""
from fractions import Fraction as Q
from math import isqrt
import json


def bit(z, p):
    assert z.denominator % p
    a = z.numerator * pow(z.denominator, -1, p) % p
    assert a
    return int(pow(a, (p-1)//2, p) == p-1)


def independent(rows):
    assert len(rows) == 2 and all(any(r) for r in rows) and rows[0] != rows[1]


def is_cube(a):
    lo, hi = 0, 1
    while hi**3 < a:
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3 >= a:
            hi = m
        else:
            lo = m
    return hi**3 == a


D, E, F = 721, 35929, 35208
N = D*E*F
seed = [(2, 9, 33), (15, 16, 34)]
out = {'elliptic_quotients': [], 'genus_two_quotients': []}
elliptics = []
for n, i, j, cert in [(D,0,1,[(5,3),(23,16)]), (E,0,2,[(7,3),(11,3)]),
                      (F,1,2,[(7,3),(7,5)])]:
    pts = [(Q(12*n, s[j]-s[i]), Q(36*n*(s[j]+s[i]), s[j]-s[i])) for s in seed]
    elliptics.append((n, pts, cert))
pts = []
for x,y,z in seed:
    m = (y-x)*(z-x)*(z-y)
    delta = 3*m*(4*N-m**3)
    assert isqrt(delta)**2 == delta
    pts.append((Q(12*N, m), Q(12*N*isqrt(delta), m**2)))
elliptics.append((N,pts,[(23,18),(37,11)]))
for n,points,cert in elliptics:
    assert not is_cube(432*n*n)
    for x,y in points:
        assert y**2 == x**3-432*n*n
    rows = []
    for p,e in cert:
        assert 6*n%p and (e**3-432*n*n)%p==0
        rows.append([bit(x-e,p) for x,y in points])
    independent(rows)
    out['elliptic_quotients'].append({'twist':n, 'x':[str(x) for x,y in points],
                                      'tests':cert, 'bits':rows})

for i,j,k,prime,constants,tests in [
    (0,1,2,73,[31,45],[(13,3,1),(13,9,3)]),
    (0,2,1,139,[51,118],[(41,34,3),(47,45,40)]),
    (1,2,0,97,[5,60],[(47,28,9),(37,15,2)])
]:
    d=seed[0][j]**3-seed[0][i]**3
    e=seed[0][k]**3-seed[0][i]**3
    f=lambda t:t**6+(4*e-2*d)*t**3+d*d
    p=prime
    cubes={i**3%p for i in range(p)}
    assert p%3==1 and all(t not in cubes for t in constants)
    r,s=constants
    assert r!=s and (r+s+4*e-2*d)%p==0 and (r*s-d*d)%p==0
    pts=[]
    for col in seed:
        t=Q(col[i]*col[j],col[k])
        y=2*col[i]**3+d-t**3
        assert y*y==f(t)
        pts.append(t)
    rows=[]
    for p,r,s in tests:
        assert (6*d*e*(d-e))%p and r!=s and f(r)%p==f(s)%p==0
        rows.append([bit((t-r)*(t-s)*r*s,p) for t in pts])
    independent(rows)
    out['genus_two_quotients'].append({'d':d,'e':e,'t':[str(t) for t in pts],
              'irreducible_cubic_factors_mod':prime, 'constants':constants,
              'tests':tests,'bits':rows})
out['jacobian_rank_lower_bound']=2*(len(elliptics)+3)
print(json.dumps(out, indent=2))
