#!/usr/bin/env python3
"""Supplemental exact arithmetic proof for Masoumi Conjecture 3.
Source: https://mathoverflow.net/a/499436

This is a separate supplement, not a replacement of the frozen Lean proof,
not a repository submission, and not a Lean verification receipt.

For m >= 8 use m-2 copies of X = diag(34,43), then Y,Z, where
Y = [[13,18],[18,28]], Z = [[13,-18],[-18,28]].
These are 3 times the original m=8 counterexample matrices after adding
(1/3)I to each. X has eigenvalues 34,43; Y,Z have eigenvalues 1,40.

Write L=tr((sum A_i)(sum A_i^(m-1))) and
R=(m-1)sum tr(A_i^m)+m tr(A_1 ... A_m). All traces are real.
Set p=m-2. Then the sum of the matrices is diag(34p+26,43p+56).
The sum of their (m-1)st powers is diagonal with entries
  p*34^(m-1)+(18+8*40^(m-1))/13,
  p*43^(m-1)+(8+18*40^(m-1))/13.
This follows from the original rank-one Y0,Z0, each satisfying B^2=13B,
by writing Y=I+3Y0 and Z=I+3Z0, so Y^r=I+(40^r-1)Y0/13.
Also sum tr(A_i^m)=p*(34^m+43^m)+2*(1+40^m), and
tr(X^p Y Z)=-155*34^p+460*43^p (the diagonal entries of YZ).
Substitution and collection of powers gives
  13(L-R)=(7072-1521m)*34^p+(1287m-14534)*43^p
           +(240m+6560)*40^p+930m-970.
For m=8,...,12 the gap is positive by exact integer computation below.
For m>=13, 1287m-14534>0 and 43^p>6*34^p, since 43^11>6*34^11.
Thus the first two terms exceed (6201m-80132)*34^p>0.
The remaining terms are positive. This proves L>R for all m>=8.

Uniform-shift robustness of the original m=8 witness:
Let X0=diag(11,14), Y0=[[4,6],[6,9]], Z0=[[4,-6],[-6,9]].
Use six X0+tI, then Y0+tI,Z0+tI. The gap is exactly
  f(t)=51233976-126936360t-67646456t^2-14611864t^3
               -1766840t^4-131688t^5-6120t^6.
Indeed the dense expression is polynomial of degree at most eight;
the equality is verified at nine distinct integer arguments by exact
matrix arithmetic below, which proves the polynomial identity.
For t>=0, f strictly decreases (all nonconstant coefficients negative).
The matrices are positive definite for t>0. Since f(0)>0 and f(1)<0,
there is a unique positive zero alpha, and every 0<t<alpha violates the
inequality. Exact rational sign tests give 33807/100000<alpha<33808/100000.
In particular t=1/3 works: f(1/3)=68205224/81. Homogeneity of degree
8 gives 3^8*f(1/3)=5524623144, the first gap in the new family.
No claim about the minimum possible m or matrix entries is made.
"""
from fractions import Fraction
from functools import reduce

I = ((1,0),(0,1))
O = ((0,0),(0,0))
X0 = ((11,0),(0,14))
Y0 = ((4,6),(6,9))
Z0 = ((4,-6),(-6,9))
X = ((34,0),(0,43))
Y = ((13,18),(18,28))
Z = ((13,-18),(-18,28))


def add(a,b):
    return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))


def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def scale(t,a):
    return tuple(tuple(t*x for x in row) for row in a)


def power(a,n):
    return reduce(mul,[a]*n,I)


def tr(a):
    return a[0][0]+a[1][1]


def det(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def sides(a):
    m=len(a)
    s=reduce(add,a,O)
    t=reduce(add,(power(b,m-1) for b in a),O)
    l=tr(mul(s,t))
    r=(m-1)*sum(tr(power(b,m)) for b in a)+m*tr(reduce(mul,a,I))
    return l,r


def formula13(m):
    p=m-2
    return ((7072-1521*m)*34**p+(1287*m-14534)*43**p
            +(240*m+6560)*40**p+930*m-970)


def gap_shift(t):
    a=[add(b,scale(t,I)) for b in [X0]*6+[Y0,Z0]]
    l,r=sides(a)
    return l-r


def poly(t):
    c=[51233976,-126936360,-67646456,-14611864,-1766840,-131688,-6120]
    return sum(coef*t**i for i,coef in enumerate(c))


def main():
    for a,b in zip([X,Y,Z],[X0,Y0,Z0]):
        assert a==add(scale(3,b),I)
        assert a[0][1]==a[1][0] and a[0][0]>0 and det(a)>0
    assert tr(Y)==tr(Z)==41 and det(Y)==det(Z)==40
    for m in range(2,65):
        l,r=sides([X]*(m-2)+[Y,Z])
        assert 13*(l-r)==formula13(m),m
    for m in range(8,13):
        l,r=sides([X]*(m-2)+[Y,Z])
        assert l>r
        print(f'm={m}: L-R={l-r}')
    assert sides([X]*6+[Y,Z])==(679010738832512,679005214209368)
    assert 43**11>6*34**11 and 1287*13-14534>0 and 6201*13-80132>0
    # Nine distinct evaluation points identify a polynomial of degree <=8.
    for t in range(9):
        assert gap_shift(t)==poly(t),t
    a,b=Fraction(33807,100000),Fraction(33808,100000)
    assert poly(a)>0>poly(b)
    assert gap_shift(Fraction(1,3))==poly(Fraction(1,3))==Fraction(68205224,81)
    print('PASS: exact polynomial identity, rational root bracket, 63 dense comparisons,')
    print('positive definiteness, five finite cases, and infinite-family proof endpoints.')


if __name__=='__main__':
    main()
