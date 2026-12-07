"""Certify the numerical dual bound using rational intervals only."""

from fractions import Fraction as Q
from math import ceil, floor
import json


def exp_interval(x, order=28):
    partial = term = Q(1)
    for k in range(1, order+1):
        term *= x/k
        partial += term
    first_unseen = term*x/(order+1)
    return partial, partial + first_unseen/(1-x/(order+2))


def log_interval(x, order=20):
    assert x >= 1
    z = (x-1)/(x+1)
    partial = 2*sum(z**(2*k+1)/(2*k+1) for k in range(order))
    return partial, partial + 2*z**(2*order+1)/((2*order+1)*(1-z*z))


def value_and_slope(t):
    r = Q(3,4)
    elo, ehi = exp_interval(t)
    xlo, xhi = t*ehi/(ehi-1), t*elo/(elo-1)
    vlo = r*log_interval(xlo)[0] - t/4
    vhi = r*log_interval(xhi)[1] - t/4
    slo = r*(1/t-1/(elo-1)) - Q(1,4)
    shi = r*(1/t-1/(ehi-1)) - Q(1,4)
    return vlo, vhi, slo, shi


def main():
    envelope_cases = 0
    for t in (Q(1,4), Q(1), Q(2), Q(17,5)):
        for i in range(-12, 89):
            h = Q(i,16)
            sel = min(1, max(0, h/t))
            maximum = sel*h-t*sel*sel/2
            for j in range(65):
                u = Q(j,64)
                assert h*u - t*u*u/2 <= maximum
                envelope_cases += 1
    left, right = Q(2149,1000), Q(2150,1000)
    llo, lhi, ldlo, ldhi = value_and_slope(left)
    _, _, _, rdhi = value_and_slope(right)
    assert ldlo > 0 > rdhi
    # Concavity bounds the maximum by the upper tangent at the left endpoint.
    upper = lhi + ldhi*(right-left)
    assert Q(12948,100000) < llo < upper < Q(12949,100000)
    assert value_and_slope(Q(2))[0] > Q(1,10)
    print(json.dumps({
        "rational_envelope_tests": envelope_cases,
        "v": "1/4",
        "maximizing_t_enclosure": ["2149/1000", "2150/1000"],
        "maximum_gain_enclosure_millionths": [floor(10**6*llo), ceil(10**6*upper)],
        "t_two_gain_exceeds": "1/10",
    }, indent=2))


if __name__ == "__main__":
    main()
