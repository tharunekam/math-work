"""Transport the rank-five Hurwitz bounds to the isolated square extremal zero."""
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
from rank5_coefficients import degree as d, square, offset
from check_rank5_radius import checked
import json,sys
sys.set_int_max_str_digits(0)

def value(poly,t):
    v=0
    for c in reversed(poly):v=v*t+c
    return v

def run(exe):
    p=square();assert p[0]>0
    left,right=F(10429,10000),F(1043,1000)
    assert value(p,left)>0 and value(p,right)<0
    derivative=[i*v for i,v in enumerate(p) if i]
    slope_upper=value(derivative,left)+sum(
        abs(sum(c*comb(k,j)*left**(k-j) for k,c in enumerate(derivative) if k>=j))*(right-left)**j
        for j in range(1,d))
    assert slope_upper<0
    T=2**d*sum(abs(c)*2**k for coeff in offset().values() for k,c in enumerate(coeff))
    L=d*d*factorial(d)*T**d
    lo,hi=left,right
    while (hi-lo)*L>F(1,16):
        mid=(lo+hi)/2
        at=value(p,mid)
        assert at
        if at>0:lo=mid
        else:hi=mid
    assert value(p,lo)>0 and value(p,hi)<0 and (hi-lo)*L<=F(1,16)
    print('root isolated, denominator bits',lo.denominator.bit_length(),'global derivative bits',L.bit_length(),flush=True)
    rows,g=checked(lo,exe)
    report=[]
    for i,row in enumerate(rows):
        lower=row['minimum_nonconstant'] if i==0 else row['minimum']
        lp=F(lower)*F(g,lo.denominator**d)**max(i,1)
        assert lp>(hi-lo)*L
        report.append(dict(order=i,support=(d*max(i,1)+1)**2,
                           min_canonical_gt_one=lp>1))
    return dict(rank=5,square_primitive_low_to_high=p,left=str(left),right=str(right),
                square_derivative_upper=str(slope_upper),lo=str(lo),hi=str(hi),T=str(T),L=str(L),
                transported=report)

if __name__=='__main__':
    r=run(Path(sys.argv[1]).resolve())
    print(json.dumps(r,indent=2))
