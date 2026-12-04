"""Certify the full mod-three dimension from bad-prime valuations and four good primes."""
from data import *
def add(P,Q,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and (y+v)%p==0:return None
    g=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(g*g-x-u)%p;return z,(g*(x-z)-y)%p
def times(P,n,p):
    R=None
    while n:
        if n%2:R=add(R,P,p)
        n//=2
        if n:P=add(P,P,p)
    return R
rows=M[list(piv),:].tolist()
for p in (11,29,47,101):
    assert p%3==2 and (p+1)%9 and d%p
    pts=[tuple(v.numerator*pow(v.denominator,-1,p)%p for v in q) for q in G+[T]]
    xs=[times(q,(p+1)//3,p) for q in pts];t=xs[-1];tab=[None,t,add(t,t,p)]
    assert t and times(t,3,p) is None
    row=[tab.index(q) for q in xs];rows.append(row);print(p,row)
det=int(Matrix(rows).det())%3;assert det
print('valuation and elliptic rows yield determinant modulo three',det)
