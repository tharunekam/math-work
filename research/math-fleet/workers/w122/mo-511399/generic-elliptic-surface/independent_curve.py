"""Independent exact group-law audit over Q(t) using SymPy's polynomial fraction field."""
from sympy import QQ
from sympy.polys.fields import field
from fractions import Fraction
import json

K,t=field("t",QQ)
ell=t*(t-1)**2
r=(-ell,-(t-1)**2,-t)
a2=-sum(r)
a4=sum(r[i]*r[j] for i in range(3) for j in range(i))
a6=-r[0]*r[1]*r[2]
def f(x): return x**3+a2*x**2+a4*x+a6
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    if x==u and y==-v: return None
    if x==u:
        m=(3*x*x+2*a2*x+a4)/(2*y)
    else:
        m=(v-y)/(u-x)
    z=m*m-a2-x-u
    w=-y+m*(x-z)
    assert w*w==f(z)
    return z,w
P=(K.zero,ell)
assert P[1]**2==f(P[0])
twice=add(P,P)
thrice=add(twice,P)
six=add(thrice,thrice)
twelve=add(six,six)
x=twelve[0]
def ratio_at_leading(x):
    return str(QQ.to_sympy(x.numer.LC/x.denom.LC))
assert (x.numer.degree(),x.denom.degree(),ratio_at_leading(x))==(60,56,'1/144')
assert twelve[1].numer.degree()-twelve[1].denom.degree()==6
T=[None]+[(e,K.zero) for e in r]
rows=[]
polys=set()
for n,N in enumerate([None,P,twice,thrice]):
    for label,S in zip(['O','-ell','-(t-1)^2','-t'],T):
        R=add(N,S)
        if R is None:
            rows.append([n,label,'O'])
            continue
        x=R[0]/ell
        if x.denom.degree()==0:
            pretty=str(x)
            polys.add(pretty)
            rows.append([n,label,pretty])
        else:
            rows.append([n,label,'nonpolynomial',x.numer.degree(),x.denom.degree()])
assert polys=={str(K(-1)),str(K(0)),str(t-3),str((t-4)/4)}
print(json.dumps({'U12_numerator_degree':60,'U12_denominator_degree':56,'U12_at_infinity_after_scaling':'1/144','V12_at_infinity_after_scaling':ratio_at_leading(twelve[1]),'translates':rows},indent=2))
