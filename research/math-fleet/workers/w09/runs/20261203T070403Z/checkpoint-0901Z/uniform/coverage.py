"""Verify all exceptional H2 coupon-avoidance cuts with exact integers."""
from math import comb, lcm
from fractions import Fraction
import json
from pathlib import Path

def coverage(n,h):
    r=2*n-2
    rhs=Fraction()
    for s in range(n):
        q,b=divmod(r-2*s,n)
        if q and h<n:continue
        if s<=h and b<=h:
            rhs+=Fraction((2 if s==0 else 1)*comb(h,s)*comb(h,b),2**n*comb(n,b))
    lhs=Fraction(h,n)**r
    return lhs,rhs

def main():
    rows=[]
    for n in range(4,52):
        vals=[(Fraction(rhs,lhs),h) for h in range(1,n)
              for lhs,rhs in [coverage(n,h)]]
        worst,h=max(vals)
        assert worst<=1
        rows.append({'n':n,'h':h,'largest_rhs_over_lhs':str(worst)})
    print(json.dumps(rows,indent=2))
if __name__=='__main__':main()
