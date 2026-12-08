"""Compute exact rational amplitude constraints for all pairs of cells of the 24-ray grid."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


def mul(x,y):
    a,b=x
    c,d=y
    return a*c+3*b*d,a*d+b*c


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def neg(x):
    return -x[0],-x[1]


def complex_mul(x,y):
    a,b=x
    c,d=y
    return add(mul(a,c),neg(mul(b,d))),add(mul(a,d),mul(b,c))


def gen(a,b):
    v=((F(1),F(0)),(F(0),F(0)))
    A=((F(1),F(0)),(F(1),F(0)))
    B=((F(3,2),F(0)),(F(0),F(1,2)))
    for z in [A]*a+[B]*b:
        v=complex_mul(v,z)
    return v


def dot(x,y):
    return add(mul(x[0],y[0]),mul(x[1],y[1]))


def sqrt_rational(q):
    if q<0:
        return None
    n,d=isqrt(q.numerator),isqrt(q.denominator)
    return F(n,d) if n*n==q.numerator and d*d==q.denominator else None


FREQ=[F(37,20),F(2),F(61,28),F(34,15),F(5,2),F(7,2),F(4)]
CELLS=list(product(range(4),range(6)))


def amplitudes(i,j):
    ki,kj=2**i[0]*3**i[1],2**j[0]*3**j[1]
    a,b=dot(gen(*i),gen(*j))
    if not b:
        return None
    possible=set()
    for f in FREQ:
        for sign in [-1,1]:
            w=2*(a+sign*f*abs(b))
            d=sqrt_rational(w*w-4*ki*kj)
            if d is not None:
                for t in [(w+d)/(2*kj),(w-d)/(2*kj)]:
                    if sign*t>0:
                        possible.add(t)
    return possible


if __name__=='__main__':
    total=[]
    row=[]
    for i in CELLS:
        count=0
        for j in CELLS:
            v=amplitudes(i,j)
            assert (v is None)==(i[0]==j[0] or i[1]==j[1])
            if v is not None:
                count+=len(v)
                if i==(0,0):
                    row.append([*j,list(map(str,sorted(v)))])
        total.append(count)
    assert len(set(total))==1
    print(json.dumps({"base_cell":[0,0],"rows":[["row","column","signed rational amplitudes"],*row],
                      "nonrational_neighbors_passing_slope_test_per_anchor":total[0],
                      "all_24_anchors_checked":True},indent=2))
