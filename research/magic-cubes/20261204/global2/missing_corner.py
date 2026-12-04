"""Full height-forced enumeration in the two known directions of the index-16 seed."""
from fractions import Fraction as F
from math import isqrt
import sys
from pathlib import Path

from index16_control import triple,height
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global'))
from fixed_t_heights import add


def weierstrass(a,b,D):
    return 12*D/(a+b),36*D*(a-b)/(a+b)


def difference_ordinate(point,D):
    X,Y=point
    a,b=(36*D+Y)/(6*X),(36*D-Y)/(6*X)
    return (a**3-b**3)/D


def height_interval(point,D):
    n=height(difference_ordinate(point,D)).bit_length()
    return n-4,n+2


def signed_multiples(P,nmax):
    R=None
    points={0:None}
    for i in range(1,nmax+1):
        R=add(R,P)
        points[i]=R
        points[-i]=(R[0],-R[1])
    return points


def minimum_degree_certificates(grid,i,verbose=True):
    r=grid[0][1]
    s,u=grid[i]
    D=s**3-1
    # Rational torsion would require one of these two positive rationals to be a cube.
    from sympy import integer_nthroot
    for t in (D,D/2):
        assert not (integer_nthroot(t.numerator,3)[1] and integer_nthroot(t.denominator,3)[1])
    P=weierstrass(s,F(-1),D)
    Q=weierstrass(u,-r,D)
    A0,A1=height_interval(P,D)
    B0,B1=height_interval(Q,D)
    C0,C1=height_interval(add(P,Q),D)
    # Bound the coefficient of 2mn in the quadratic form.
    dot_min=F(C0-A1-B1,2)
    dot_max=F(C1-A0-B0,2)
    dot=max(abs(dot_min),abs(dot_max))
    # Gershgorin suffices for these two integral bases. Rank follows when positive.
    lower=min(A0,B0)-dot
    assert lower>0
    # Upper bound for new ordinate: H(w) ≤ 2 H(s)^3 H(r)^3, canonical error < 2 bits.
    upper=3*(height(s).bit_length()+height(r).bit_length())+3
    normcap=int(upper/lower)
    coeffcap=isqrt(normcap)
    # Every nonzero rational lattice vector has hhat/log2>1.8 (7^5>2^14).
    # Hermite's 2-dimensional bound gives area≥sqrt(3)/2 times this minimum.
    # Area of known lattice ≤sqrt(A1*B1). Square and compare using integers.
    indexcap=isqrt((100*A1*B1)//243)
    if verbose:
        print("axis",i,"basis squared norm intervals",A0,A1,B0,B1,"dot interval",dot_min,dot_max,
              "least eigenvalue lower",lower,"max new norm",upper,"m²+n² cap",normcap,
              "saturation index bound",indexcap,flush=True)
    return D,P,Q,indexcap,normcap


def enumerate_missing(grid,i):
    from sympy import integer_nthroot
    r=grid[0][1]
    other=grid[3-i][0]
    D,P,Q,_,normcap=minimum_degree_certificates(grid,i)
    radius=isqrt(normcap)
    ptab=signed_multiples(P,radius)
    qtab=signed_multiples(Q,radius)
    hits=0
    for m in range(-radius,radius+1):
        for n in range(-radius,radius+1):
            if not 0<m*m+n*n<=normcap:continue
            R=add(ptab[m],qtab[n])
            if R is None or R[0]==0:continue
            X,Y=R
            x=(Y-36*D)/(6*X)
            if x<=1 or x==r or height(x)>height(r):continue
            C=x**3+other**3-1
            snum,yes=integer_nthroot(C.numerator,3)
            if not yes:continue
            sden,yes=integer_nthroot(C.denominator,3)
            if not yes:continue
            print("EXACT CANDIDATE",i,m,n,x,F(snum,sden),flush=True)
            hits+=1
    print("axis",i,"new exact candidates",hits,flush=True)


if __name__=='__main__':
    grid,_=triple(10000)
    for i in [1,2]:
        enumerate_missing(grid,i)
