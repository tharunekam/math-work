#!/usr/bin/env python3
"""Rational enclosing sums for the stationary positive-difference kernel integral."""
from math import isqrt
import json

count = 1 << 16
scale = 10**12


def lower_value(i):
    # theta = 2 arctan(i/count), t = sin(theta)^2 = A/B.
    u = count * count + i * i
    A = (2 * i * count) ** 2
    B = u * u
    # g^2 = (2 n^2/u)^2 * 2(1+t)/(1+t+t^2).
    num = 8 * count**4 * (B + A) * B
    den = u * u * (B * B + B * A + A * A)
    return isqrt(scale * scale * num // den)


values = [lower_value(i) for i in range(count+1)]
assert all(a>=b for a,b in zip(values, values[1:]))
den = count*scale
lo = sum(values[1:])
hi = sum(x+1 for x in values[:-1])
assert lo*10000 > 20393*den and hi*10000 < 20394*den
# For D=2, sqrt(6)<24495/10000. phi(1/16)=81/32.
# (sqrt(6)/I - 1)/(81/32) < 8/100.
assert (24495*den-10000*lo)*32*100 < 8*81*10000*lo
print(json.dumps(dict(N=count,scale=scale,integral_lower_num=lo,integral_upper_num=hi,
                      common_den=den,severe_contraction_percent_strict_upper=8)))
