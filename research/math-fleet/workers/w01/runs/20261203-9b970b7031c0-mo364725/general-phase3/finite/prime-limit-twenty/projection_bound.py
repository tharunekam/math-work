"""Exact rational verification of the two-prime obstruction bounds for m <= 12."""
from fractions import Fraction
from math import comb
import json


def obstruction_ratio(m, h):
    # r < 3 is impossible for a deficient cut: Q-rank <= 3, and every
    # nonzero 3-minor is a unit or twice a unit, hence survives mod q >= 3.
    possible_r=[r for r in range(3,h) if h<=2**r-1 and h<=2**(r-1)+5]
    if not possible_r:
        return None
    r=min(possible_r)
    N=comb(m,3); K=comb(m-1,2)
    norm=Fraction(3,2)**h
    diagonal=Fraction(m-3,m)**h
    trace=Fraction(N-h,N)**K
    upper_squared=norm*min(diagonal,trace)
    lower_squared=4*Fraction(3,2)**(2*(r+1))
    return upper_squared/lower_squared, r


def summarize(m):
    R=comb(m-1,3)
    ratios=[]
    for h in range(1,R+1):
        candidate=obstruction_ratio(m,h)
        if candidate is None:
            continue
        ratio,r=candidate
        ratios.append((ratio,h,r))
    if not ratios:
        return {'m':m,'R':R,'arithmetically_possible_r_h_pairs':False}
    maximum,h,r=max(ratios)
    assert maximum<1
    return {'m':m,'R':R,'max_upper_div_lower_squared_numerator':str(maximum.numerator),
            'max_upper_div_lower_squared_denominator':str(maximum.denominator),'attained_h':h,
            'least_binary_rank_used':r,'max_upper_div_lower_squared_approx':float(maximum)}


if __name__=='__main__':
    print(json.dumps([summarize(m) for m in range(4,13)],indent=2))
