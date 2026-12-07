"""Exact rational verification of the centered product and inverse-series formulas."""
from fractions import Fraction as F
from math import factorial
import json

def multiply(a,b,n):
    z=[F(0)]*(n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b[:n+1-i]):
            z[i+j]+=x*y
    return z

def power(a,p,n):
    y=[F(1)]+[F(0)]*n
    while p:
        if p%2:y=multiply(y,a,n)
        p//=2
        if p:a=multiply(a,a,n)
    return y

def choose(x,j):
    p=F(1)
    for i in range(j):p*=x-i
    return p/factorial(j)

def verify():
    rows=[]; coefficients=0; centered=0
    for d in range(4,99,2):
        # The coefficient just below the top order cancels exactly by centering.
        assert sum(F(2*j-d-1,2) for j in range(1,d+1))==0
        centered+=1
        if d<6:continue
        n=d//3+2
        # F=w/z, so F^d=(1+zF)^(d-4).
        y=[choose(F(j*(d-4),d),j-1)/j for j in range(1,n+2)]
        lhs=power(y,d,n); rhs=power([F(1)]+y[:-1],d-4,n)
        assert lhs==rhs
        coefficients+=len(lhs)
        if d%3==0:
            j=d//3
            assert y[j-1]==choose(F(j)-F(4,3),j-1)/j and y[j-1]>0
            rows.append([d,str(y[j-1])])
    return dict(centeredDegrees=centered,verifiedDegrees=47,exactCoefficients=coefficients,nonzeroConstantFactors=rows)
if __name__=='__main__':print(json.dumps(verify()))
