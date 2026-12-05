"""Exact first interior residue at rank 7 on every m-by-8 board."""
from functools import lru_cache
import sympy as s
from math import factorial
k,n=7,8
m=s.symbols('m')
states=[(i,d) for i in range(1,k+1) for d in range(i)]
a={(i,d):m*n*(i-d)/(k*(m-d)*(n-k+i)) for i,d in states}
v=(k-1,1)
u=s.factor(1/a[v])
def den(i,d): return s.factor(1-a[i,d]*u)
@lru_cache(None)
def pair(i,d):
    if i>k:return (1,0)
    if d==i:return pair(i+1,d)
    pd=(i-d)/(m-d)
    nxt=pair(i,d+1); oth=pair(i+1,d)
    val=s.factor(pd*nxt[0]+(1-pd)*oth[0]); res=s.factor(pd*nxt[1]+(1-pd)*oth[1])
    if (i,d)==v:
        assert res==0
        return 0,s.factor(k*k*val/a[v])
    z=den(i,d)
    assert z!=0,(i,d)
    return s.factor(val/z),s.factor(res/z)
raw=pair(1,0)[1]
boundary=[q for q in states if q[0]==k or q[1]==0]
res=s.factor(raw*s.prod(den(*q) for q in boundary)*s.Rational(k**k,factorial(k)))
P=3*m**4-242*m**3-13367*m**2-91802*m-119592
Q=24453*m**4-616140*m**3+5830687*m**2-24562216*m+38865591
expected=282475249*(m-1)*(9*m-49)*P*Q/(1132462080000000*m**7*(m-6)**4)
assert s.factor(res-expected)==0
assert s.Poly(Q.subs(m,m+7),m).all_coeffs()==[24453,68544,80929,44338,9375]
assert list(map(s.sign,s.Poly(P,m).all_coeffs()))==[1,-1,-1,-1,-1]
assert (P.subs(m,119),P.subs(m,120))==(-6540832,283368)
assert res.subs(m,120)==s.Rational(557445387812443438119602769139,951873639642865808179200000000000000)
print("Exact symbolic residue identity holds; the sign changes between m=119 and m=120.")
print(res)
