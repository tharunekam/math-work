"""Independently reconstruct normalized square matching laws by scalar interpolation."""

from fractions import Fraction as F
from math import comb, gcd, lcm
from pathlib import Path
import re
import sys


def add(a, b):
    return [x+y for x,y in zip(a+[0]*max(0,len(b)-len(a)),
                                b+[0]*max(0,len(a)-len(b)))]


def multiply(a, b):
    product = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            product[i+j] += u*v
    return product


def derivative(a):
    return [i*a[i] for i in range(1,len(a))]


def evaluate(a, x):
    ans = 0
    for coefficient in reversed(a):
        ans = ans*x+coefficient
    return ans


def scalar(k,u):
    """The physical recurrence in row/column coordinates at t=k*u."""
    t = k*u
    old = [F(1)]
    for row in range(1,k+1):
        new=[]
        for column in range(row+1):
            rhs = old[column-1] if column else 0
            if column:
                rhs += F((row-column+1)*t,row)*new[-1]
            if column<row:
                rhs += F(old[column],k-column)
                rhs /= 1 - F((row-column)*t,(k-column)*row)
            new.append(rhs)
        old = new
    return old[-1]


def reconstruct(k):
    poles = [F(k*(k-i-j),(k-i)*(k-j)) for i in range(k) for j in range(k-i)]
    denominator = [1]
    for pole in poles:
        denominator=multiply(denominator,[1,-pole])
    d=k*(k-1)//2
    poly, factor = [0], [1]
    for j in range(d+1):
        u = F(-j, k+1)
        value = scalar(k,u)*evaluate(denominator,u)
        increment = (value-evaluate(poly,u))/evaluate(factor,u)
        poly=add(poly,[increment*c for c in factor])
        factor=multiply(factor,[-u,1])
    assert len(poly)==d+1 and poly[0]==1
    for u in [F(-17,29), F(-41,37)]:
        assert evaluate(poly,u) == scalar(k,u)*evaluate(denominator,u)
    return poly,denominator,poles


def hurwitz_disk(poly, radius):
    """Map the closed disk to the right half-plane and use exact Routh rows."""
    degree=len(poly)-1
    # (1+w)^d P(R(1-w)/(1+w)).
    transform=[F(0)]*(degree+1)
    for j,p in enumerate(poly):
        coeff=p*radius**j
        for a in range(j+1):
            weight=coeff*(-1)**a*comb(j,a)
            for b in range(degree-j+1):
                transform[a+b] += weight*comb(degree-j,b)
    assert transform[-1] == evaluate(poly,-radius) > 0 and transform[0]>0
    common=lcm(*(z.denominator for z in transform))
    descending=[int(common*z) for z in reversed(transform)]
    width=(degree+2)//2
    row0=(descending[::2]+[0]*width)[:width]
    row1=(descending[1::2]+[0]*width)[:width]
    assert row0[0]>0 and row1[0]>0
    for _ in range(degree-1):
        nxt=[row1[0]*x-row0[0]*y for x,y in zip(row0[1:],row1[1:])]+[0]
        assert nxt[0]>0
        factor=gcd(*nxt)
        row0,row1=row1,[v//factor for v in nxt]
    return degree+1


def review(k, radius, tail=None):
    P,Q,poles = reconstruct(k)
    deg = len(P)-1
    routh_rows=hurwitz_disk(P,radius)
    rest=[a for a in poles if a!=1]
    assert len(poles)-len(rest)==2*k-1 and all(0<a<1 for a in rest)
    bound=lambda j: len(rest)*max(rest,default=0)**j+deg/radius**j
    if tail is None:
        top=1
        while bound(top)>=1:
            top*=2
        lo=1
        while lo<top:
            mid=(lo+top)//2
            if bound(mid)<1:
                top=mid
            else:
                lo=mid+1
        tail=lo
    assert bound(tail)<1 and (tail==1 or bound(tail-1)>=1)
    # d/du log(P/Q) = (P'Q-PQ')/(PQ).
    top=add(multiply(derivative(P),Q),[-x for x in multiply(P,derivative(Q))])
    bot=multiply(P,Q)
    # The raw pole denominators need not clear the numerator at a given degree;
    # enlarge the scale when needed, and verify integrality explicitly.
    B=lcm(*(p.denominator for p in poles))
    for d,c in enumerate(P):
        if (c*B**d).denominator!=1:
            B=lcm(B,c.denominator)
    U=[x*B**(i+1) for i,x in enumerate(top)]
    V=[x*B**i for i,x in enumerate(bot)]
    assert all(int(v)==v for v in U+V) and V[0]==1
    U,V = list(map(int,U)),list(map(int,V))
    output=[]
    for j in range(tail-1):
        h=U[j] if j<len(U) else 0
        h-=sum(V[t]*output[j-t] for t in range(1,min(j,len(V)-1)+1))
        assert k*B**(j+1)<=h<=2*k*B**(j+1)
        output.append(h)
    print(f'k={k}: interpolated exact polynomial at {deg+1} physical arguments; '
          f'2 additional readbacks, {routh_rows} positive Hurwitz rows, {len(output)} finite logarithmic-derivative inequalities passed, tail {tail}',flush=True)


if __name__=='__main__':
    if sys.argv[1]=='--extend':
        for arg in sys.argv[2:]:
            k=int(arg)
            review(k,1+F(1,2*k*k))
        sys.exit()
    for line in Path(sys.argv[1]).read_text().splitlines():
        m=re.match(r'k=(\d+) degree=\d+ radius=(\d+/\d+) tail_from=(\d+)',line)
        if m:
            review(int(m[1]),F(m[2]),int(m[3]))
