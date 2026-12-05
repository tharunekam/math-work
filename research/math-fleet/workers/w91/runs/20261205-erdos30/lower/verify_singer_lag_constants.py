#!/usr/bin/env python3
"""Exact finite-lag certificates for a normalized Singer maximum spacing."""
from fractions import Fraction as F
from math import isqrt
import json

ETA = F(1,20_000_000)
PI_UPPER = F(22,7)


def one_sided_transports(n, delta, c):
    e = delta + ETA
    assert F(1,2)+e < c < 1-ETA
    results = [[], []]
    for j in range(1,n):
        if j == 1:
            for v in results:
                v.append(2*e)
            continue
        b = j + F(1,2) - c
        left = 2*e*(1+b*(1/(c-F(1,2)-e)-1))
        right = 2*e*(1-b+sum(c*s/(F(s,2)-ETA)+b*s/(F(s,2)-c-ETA) for s in range(2,j+1)))
        results[0].append(left)
        results[1].append(right)
    return results


def check(weights, delta, c, frequency):
    n = len(weights)
    A = [sum(weights[i]*weights[i+j] for i in range(n-j)) for j in range(n)]+[0]
    if frequency == "3pi":
        t = 3*PI_UPPER
        cosine_mean = -2/t
        magnitudes = [F(A[j]+A[j+1]) for j in range(1,n)]
    else:
        assert frequency == "8pi/3"
        t = 8*PI_UPPER/3
        root_lower = F(433,250)
        assert root_lower**2 < 3
        cosine_mean = -root_lower/t
        magnitudes = []
        for j in range(1,n):
            a,b = A[j],A[j+1]
            square = a*a+a*b+b*b
            # Ceiling at two decimal places. Integer assertions check the enclosure.
            r = isqrt(10_000*square)
            bound = F(r+(r*r<10_000*square),100)
            assert bound**2 >= square
            magnitudes.append(bound)
    sums = [sum(z*w for z,w in zip(magnitudes,side)) for side in one_sided_transports(n,delta,c)]
    upper = A[0]+2*sum(A[1:])*cosine_mean+2*t*max(sums)
    assert upper < 0
    return {"delta":str(delta),"cdf_cut":str(c),"phase_frequency":frequency,
            "weights":weights,"autocorrelations":A[:-1],"coefficient_enclosures":list(map(str,magnitudes)),
            "upper_fraction":str(upper),"upper_decimal":float(upper)}


if __name__ == "__main__":
    print(json.dumps([check([1]*9,F(1,14000),F(7,12),"3pi"),
                      check([2,5,7,8,9,9,8,7,5,2],F(1,10000),F(7,12),"8pi/3")],
                     indent=2))
