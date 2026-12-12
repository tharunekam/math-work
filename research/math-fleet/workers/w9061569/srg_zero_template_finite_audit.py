#!/usr/bin/env python3
"""Rational regression for the explicit zero-template threshold.
All profiles are scalar necessary conditions, not graph realizations.
"""
from fractions import Fraction as F
from math import ceil
from collections import Counter
import json


def audit():
    c=Counter()
    for j in (*range(12),15,25,50):
        a=4*j+3
        for eps in (F(1,100),F(1,137),F(1,1000),F(1,10000)):
            m=max(ceil(300*a**4/eps**3),8*a**5+j)
            m+=(2-m)%6
            d=m-j; N=m*m+m//2+1; k=N-1-d*(d-1)
            b=F(33*a**3,1)/(eps**2*m)
            assert d>=8*a**5 and m>=300*a**4/eps**3
            assert k<=a*m and N>=m*m
            assert F(5*a*a,m)<=eps/2
            assert F(2*a,m)<=eps and F(a**3+1,m)<=eps
            assert b<=eps/(8*a)<=F(1,100) and 4*a*b<=eps/2
            assert F(3,2)-3*eps/2>=F(7,5)
            assert F(7,5)-(1+eps)>=F(3,10)
            assert (1-b)*F(21,50)-b>eps
            assert F(1,2)-5*eps/2>=F(2,5)
            assert F(81,100)*F(2,5)-2*eps-b>eps
            assert F(1,2)-5*eps/2-b>=F(1,2)-3*eps
            assert (F(1,2)-3*eps)*(1-4*eps)>=F(1,2)-5*eps
            c['explicit_threshold_checks']+=1
            for h in range(1,2*a+1):
                for s in range(1, int((h+F(3,2)+5*eps/2)/2)+1):
                    lo=max(F(0), (2*s-F(3,2)-5*eps/2)/h)
                    hi=min(F(1), (2*s-F(3,2)+5*eps/2)/h)
                    if hi<lo: continue
                    assert s>=1 and h*lo>=F(2,5)
                    c['feasible_good_class_intervals']+=1
                    if h==1:
                        assert s==1 and lo>=F(1,2)-5*eps/2 and hi<=F(1,2)+5*eps/2
                        c['balanced_intervals']+=1
                    else:
                        assert h-2*eps>=F(9,10)*h
                        assert h-2*eps-(1+eps)>=F(9,10)
                        assert F(81,100)*h*lo-2*eps-b>eps
                        c['moment_rejected_intervals']+=1
    return dict(sorted(c.items()))

if __name__=='__main__':
    print(json.dumps(audit(),indent=2,sort_keys=True))
