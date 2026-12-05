from fractions import Fraction
from sympy import QQ
from sympy.polys.fields import field
from functools import lru_cache
import json

K,t=field('t',QQ)
b=12*t+7
c=12*t*t+19*t+8
A=b*c
e=(-b,-c,-A)
a2=-sum(e)
a4=e[0]*e[1]+e[0]*e[2]+e[1]*e[2]
f=lambda x:(x-e[0])*(x-e[1])*(x-e[2])
S=(K.zero,A)
R=(A*(4*t+1),A*4*(2*t+1)*(3*t+1)*(4*t+3))
assert all(v*v==f(u) for u,v in [S,R])
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and y==-v:return None
    m=(3*x*x+2*a2*x+a4)/(2*y) if x==u else (v-y)/(u-x)
    z=m*m-a2-u-x
    w=-y+m*(x-z)
    assert w*w==f(z)
    return z,w

def mul(P,n):
    if n==0:return None
    if n<0:return mul((P[0],-P[1]),-n)
    if n==1:return P
    return add(add(P,P),mul(P,n-2))
def invariants(P):
    u,v=mul(P,4)
    du=u.numer.degree()-u.denom.degree()-4
    dv=v.numer.degree()-v.denom.degree()-6
    return {'h': str(Fraction(4+u.denom.degree()+max(0,du),16)),
            'pole_order_U_infinity':int(du),'pole_order_V_infinity':int(dv),
            'u_lead':str(QQ.to_sympy(u.numer.LC/u.denom.LC)),'v_lead':str(QQ.to_sympy(v.numer.LC/v.denom.LC))}
heights={n:invariants(p) for n,p in [('S',S),('R',R),('S+R',add(S,R)),('S+2R',add(S,mul(R,2)))]}
assert [heights[n]['h'] for n in ('S','R','S+R')]==['3/4','5/4','3/2']
assert heights['S+2R']['pole_order_U_infinity']==4
H=lambda i,j:3*i*i-2*i*j+5*j*j
pairs=[(i,j) for i in range(5) for j in range(-2,3) if (i>0 or j>=0) and H(i,j)<=32]
assert len(pairs)==14
cases=0;poly=[]
for i,j in pairs:
    P=add(mul(S,i),mul(R,j))
    for k,T in enumerate([None]+[(e[q],K.zero) for q in (2,1,0)]):
        cases+=1
        Q=add(P,T)
        if Q is not None:
            x=Q[0]/A
            if x==0 or x.denom.degree()==0:poly.append([i,j,k,str(x)])
D=(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)
assert {r[-1] for r in poly}==set(map(str,[K(-1),K(0),t,4*t+1,D]))
print(json.dumps({'heights_from_fourfold_multiples':heights,'torsion_translates':cases,
                  'polynomial_results':poly},indent=2))
