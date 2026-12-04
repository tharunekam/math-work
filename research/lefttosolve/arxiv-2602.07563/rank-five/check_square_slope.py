"""Rational enclosure of each dimension derivative of the extremal square root."""
from fractions import Fraction as F
from math import comb
from rank5_coefficients import offset

def value(poly,x):
    v=0
    for c in reversed(poly):
        v=v*x+c
    return v

def bounds(poly,a,b):
    centre=value(poly,a)
    radius=sum(abs(sum(c*comb(k,j)*a**(k-j) for k,c in enumerate(poly) if k>=j))*(b-a)**j
               for j in range(1,len(poly)))
    return centre-radius,centre+radius

def run():
    table=offset()
    p=table[0,0]
    a,b=F(10429,10000),F(1043,1000)
    for _ in range(160):
        t=(a+b)/2
        if value(p,t)>0: a=t
        else: b=t
    assert value(p,a)>0 and value(p,b)<0
    lo,hi=bounds(table[1,0],a,b)
    dlo,dhi=bounds([-k*c for k,c in enumerate(p) if k],a,b)
    assert lo>0 and dlo>0
    lower,upper=F(31916859095,10**12),F(31916859096,10**12)
    assert lower<lo/dhi and hi/dlo<upper
    print('Both square dimension slopes lie strictly between',lower,'and',upper)
if __name__=='__main__':
    run()
