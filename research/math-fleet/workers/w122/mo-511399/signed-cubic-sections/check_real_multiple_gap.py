"""Independently check exact residual signs on both tails of the Pell family."""
from fractions import Fraction
from math import isqrt
import json


def add(p, q, B, D):
    if p is None:
        return q
    if q is None:
        return p
    u, v = p
    w, z = q
    if u == w:
        if v == -z:
            return None
        slope = (3*u*u+2*B*u+D)/(2*v)
    else:
        slope = (v-z)/(u-w)
    result = slope*slope-B-u-w
    return result, (u-result)*slope-v


def check(t, s):
    b = 12*t+7
    c = 12*t*t+19*t+8
    A = b*c
    B = A+b+c
    D = A*(1+b+c)
    marks = [0, t, (21*t+13-3*s)//2, 4*t+1, (21*t+13+3*s)//2,
             (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
    checked = 0
    for j, x in enumerate(marks):
        y = isqrt((1+x)*(1+b*x)*(1+c*x))
        assert y*y == (1+x)*(1+b*x)*(1+c*x)
        point = Fraction(A*x), Fraction(A*y)
        current = point
        for n in range(2, 14):
            current = add(current, point, B, D)
            if n % 2 == 0:
                continue
            xn = current[0]/A
            if j == 0:
                assert 0 < xn < 1
            else:
                gap = 3*(n*n*xn-x)+n*n-1
                if j == 5:
                    assert -1 < gap < 0
                else:
                    assert 0 < gap < 1
            checked += 1
    return dict(t=t,odd_indices=[3,5,7,9,11,13],checked=checked)


tests = []
for t,s in [(4,27),(47,274)]:
    for k in range(5):
        t,s = 1057*t+184*s+736, 6072*t+1057*s+4232
        if k >= 2:
            tests.append(check(t,s))
print(json.dumps(tests,indent=2))
