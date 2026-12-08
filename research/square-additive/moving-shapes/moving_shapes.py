"""Arithmetic for a varying 3-by-many core and its dual elliptic extensions."""
from fractions import Fraction
from itertools import combinations
from math import isqrt,lcm,prod


def point_add(C,P,Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    u,v=Q
    if x==u:
        if y==-v:
            return None
        f1=sum((x+C[i])*(x+C[j]) for i,j in combinations(range(3),2))
        m=Fraction(f1,2*y)
    else:
        m=Fraction(v-y,u-x)
    r=m*m-sum(C)-x-u
    return r,m*(x-r)-y


def multiples(C,P,limit):
    points=[None,P]
    for _ in range(1,limit):
        points.append(point_add(C,points[-1],P))
    return points


def roots_of_double(C,P):
    x,y=P
    roots=[]
    for i,c in enumerate(C):
        other=[d for j,d in enumerate(C) if j!=i]
        roots.append(Fraction((x+c)**2-prod(d-c for d in other),2*y))
    return roots


def is_square(v):
    if v<0:
        return False
    v=Fraction(v)
    return isqrt(v.numerator)**2==v.numerator and isqrt(v.denominator)**2==v.denominator


def family(t,max_columns=5,s=2):
    s,t=Fraction(s),Fraction(t)
    A=[0,s*s-1,t*t-1]
    half=((1+s)*(1+t),(s+t)*(1+s)*(1+t))
    assert point_add(A,half,half)==(1,s*t)
    H=multiples(A,half,max_columns)
    B=[]; square_rows=[[],[],[]]
    for n in range(1,max_columns+1):
        roots=roots_of_double(A,H[n])
        col=point_add(A,H[n],H[n])[0]
        assert all(z*z==a+col for z,a in zip(roots,A,strict=True))
        B.append(col)
        for row,root in zip(square_rows,roots,strict=True):
            row.append(root)
    return A,B,square_rows


def extension(t):
    A,B,roots=family(t)
    C=B[:3]
    y=prod(roots[0][:3])
    P=(0,y)
    q2=point_add(C,P,P)
    q3=point_add(C,q2,P)
    extended=A+[q2[0],q3[0]]
    assert len(set(extended))==len(set(B))==5
    square_cells=[[is_square(a+b) for b in B] for a in extended]
    assert all(all(row) for row in square_cells[:3]) and all(all(row[:3]) for row in square_cells)
    D=lcm(*(r.denominator for r in roots[0][:3]))
    short_x2=9*D**2*q2[0]+3*D**2*sum(C)
    return dict(t=str(t),dual_scale=D,dual_short_weierstrass_x_of_double=str(short_x2),
                row_labels=[str(a) for a in extended],column_labels=[str(b) for b in B],
                square_cells=square_cells,number_of_squares=sum(sum(r) for r in square_cells),
                normalized_first_three_columns=str((B[2]-B[0])/(B[1]-B[0])))


if __name__=='__main__':
    import json
    print(json.dumps([extension(3),extension(4)],indent=2))
