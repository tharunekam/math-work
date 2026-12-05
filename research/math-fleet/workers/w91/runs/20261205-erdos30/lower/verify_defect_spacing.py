"""Exact finite threshold and Fourier certificates for cyclic Sidon sets."""
from fractions import Fraction as F
from math import isqrt
import json
import verify_singer_lag_constants as lag

def triangular_cost(m):
    t = (isqrt(8*m+1)-1)//2
    return t*(t+1)*(2*t+1)//6 + (t+1)*(m-t*(t+1)//2)

def verify():
    lag.ETA = F(1,500000)
    spectral = lag.check([2,5,7,8,9,9,8,7,5,2],F(1,10000),F(7,12),'8pi/3')
    smallest = None
    for k in range(63,250001):
        e = 5*k//7
        M = k*(k-1)+1+e
        usable = (k-1)//2-e//2
        m = 9 if k==63 else (k-1)//7
        assert 9 <= m <= min(35714,usable) and k <= 7*(m+1)
        coarse = 49*(m+1)**2+25000*(m+1)+5000
        assert M+5000*(e+1) <= coarse < 10000*triangular_cost(m)
        value = 10000*triangular_cost(usable)-M-5000*(e+1)
        if smallest is None or value < smallest['margin']:
            smallest = dict(k=k, missing=e, M=M, m=usable, Q=triangular_cost(usable), margin=value)
    return dict(range_checked=[63,250000],ranks_checked=250000-63+1,
                maximum_missing_fraction='5/7',worst_exact_margin=smallest,
                spectral_threshold=250000, smoothing_half_width=str(lag.ETA),
                exact_ten_point_certificate=spectral)
if __name__ == '__main__':
    print(json.dumps(verify(),indent=2))
