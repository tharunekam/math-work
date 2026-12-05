from fractions import Fraction as F
import json


def exp_bounds(q, n=160):
    assert 0 <= q < n + 2
    s = t = F(1)
    for i in range(1, n+1):
        t = t*q/i
        s += t
    return s, s + t*q/(n+1)/(1-q/(n+2))


assert exp_bounds(F(2))[1] < 10
assert exp_bounds(F(3))[0] > 14
assert exp_bounds(F(66,25))[0] > 14
assert exp_bounds(F(29,50))[1] < F(1799,1000)
assert exp_bounds(F(1,2))[1] < 2 < exp_bounds(F(1))[0]
assert exp_bounds(F(5))[0] > 144
assert exp_bounds(F(2))[0] > 5
assert 75**11 * 10**2984 < 10**3020
assert 1049**500 > 2*10**10 * 1000**500
assert 100*1000**2*7**6*3 < 4*10**13
u = F(7500,5249)
mu = F(2799,1000)
delta = mu - 2
assert 4-u*mu == F(7,10498) > F(1,2000)
assert 75*256**3 < 2**31
assert F(1,2000)*4*10**13 > 31
M = 106000
assert 1+25600/delta**2*F(66,25) < M
assert 162*M**2/delta < 23*10**11 < exp_bounds(F(29))[0]
assert 63*M/delta < exp_bounds(F(16))[0]
assert 240*M**2/delta < exp_bounds(F(29))[0]
loglogC_upper = 16 + M*29 + 2
assert 1+F(29)/F(29,50) == 51
count_upper = 500+1+F(loglogC_upper+1)*50/29+(M-1)*51
assert count_upper < 10710000
print(json.dumps({"delta": str(delta), "height_exponent": str(u), "gap_exponent": "1049/1000", "low_height_count_upper": 500, "M_upper": M, "loglog_C_upper": loglogC_upper, "per_ratio_count_upper_rational": str(count_upper), "per_ratio_strict_bound": 10710000, "all_22_strict_bound": 22*10710000}, indent=2))
