"""Exact endpoint comparisons for the 2k-by-2k interior segment."""
from fractions import Fraction as F
from math import factorial

def exp_interval(x):
    n=60
    assert abs(x)<n+2
    partial=sum(x**j/factorial(j) for j in range(n+1))
    error=abs(x)**(n+1)/factorial(n+1)/(1-abs(x)/(n+2))
    return (partial-error,partial+error)

def scale(I,c):
    return tuple(sorted([I[0]*c,I[1]*c]))

def add(I,J):
    return (I[0]+J[0],I[1]+J[1])

def J(c,T):
    return (T,T) if c==0 else scale(add(exp_interval(c*T),(-1,-1)),1/c)

def mass(v,r,T):
    if v==r==1: return (T+T*T/2,)*2
    return scale(add(scale(J(v-1,T),v),scale(J(r-1,T),-r)),1/(v-r))

def density(v,T):
    return add((1,1),scale(J(v-1,T),v))

def main():
    H,A=F(9,5),F(39,10)
    pts=[F(1),F(5,4),F(11,8),F(23,16),F(3,2)]
    ratios=[F(885,1000),F(901,1000),F(910,1000),F(976,1000)]
    for lo,hi,ratio in zip(pts,pts[1:],ratios):
        assert mass(hi,F(1),A)[1] < ratio*exp_interval(A-H)[0]*mass(lo,F(1,2),H)[0]
        assert density(hi,A)[1] < F(81,100)*mass(lo,F(1),A)[0]
    a=F(1,5)
    assert a*density(F(3,2),a)[1] < F(3,4)*exp_interval(-H)[0]*mass(F(1),F(1,2),H)[0]
    assert F(1,2)/(1-exp_interval(-A/2)[1])<F(59,100)
    print("four mass ratios below 0.885, 0.901, 0.910, 0.976; all hazard bounds below 0.81")
    print("small-T ratio below 3/4; large-T density derivative below 0.59")
if __name__=="__main__":
    main()
