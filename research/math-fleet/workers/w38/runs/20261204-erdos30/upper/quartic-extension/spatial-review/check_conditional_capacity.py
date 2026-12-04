from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


def bound(j):
    t = 2**(2*j)
    K = 2**20
    r = K*t
    n = t*t*r*(2*r-1)//2
    p = Q(t*r,n)
    rho = Q(1,64)
    M = 128*t*isqrt(r)
    # All terms normalized by p^2, then scaled by r for a dimensionless test.
    err = 17*p + Q(576,r*r) + Q(24,rho*K*r) + 12960*p*p + Q(8192*M*t,n)
    scaled_margin = Q(1,16)-r*err
    assert scaled_margin > Q(1,32)
    assert 14*p*p-5*p*p-200*p**3 > 2*p*p
    assert 14*p-2*p > 0
    return {'j':j,'r_times_11_lower_slack_over_p2':str(scaled_margin),'strict_lower_bound':'1/32'}


if __name__ == '__main__':
    print(json.dumps({'parameters':[bound(j) for j in [40,41,42,50]],'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
