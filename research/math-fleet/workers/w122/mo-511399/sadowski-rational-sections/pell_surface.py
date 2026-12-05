from sympy.polys.fields import field
from sympy import QQ
from math import isqrt
from fractions import Fraction as F
import json
K,z=field('z',QQ);g=z*z-33
t=4+(310-54*z)/g; s=27+z*(t-4)
assert s*s==33*t*t+46*t+17
b=12*t+7;c=12*t*t+19*t+8
A=b*c;B=b+c+A;C=1+b+c
def rhs(x):return K(((A*x+B)*x+C)*x+1)
def neg(p):return None if p is None else (p[0],-p[1])
def add(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;u,v=q
    if x==u:
        if y==-v:return None
        m=(3*A*x*x+2*B*x+C)/(2*y)
    else:m=(v-y)/(u-x)
    w=(m*m-B)/A-x-u
    return w,-y-m*(w-x)
def mul(p,n):
    if n<0:return neg(mul(p,-n))
    if n==0:return None
    q=mul(p,n//2);r=add(q,q)
    return add(r,p) if n%2 else r
def proot(p):
    coeff,fx=p.factor_list()
    v=K.one
    for h,e in fx:
        assert e%2==0;v*=K(h)**(e//2)
    return coeff,v
def root(x):
    n=rhs(x);a,r=proot(n.numer);b,s=proot(n.denom);q=F(int(a.numerator)*int(b.denominator),int(a.denominator)*int(b.numerator))
    v=(r/s)*isqrt(q.numerator)/isqrt(q.denominator)
    assert v*v==n
    return v
xs=[K.zero,4*t+1,(21*t+13+3*s)/2,(21*t+13-3*s)/2]
P=[(x,root(x)) for x in xs]
T=[None]+[(x,K.zero) for x in (-K.one,-1/b,-1/c)]
def height(p):
    q=mul(p,4)
    if q is None:return F(0)
    u=A*q[0]*g**4;dd=u.denom.degree();dn=u.numer.degree()
    return F(8+dd+max(0,dn-dd-8),16)
def rem(v):
    r=K.ring
    G=g.numer
    if not v:return '0'
    a,b=v.numer%G,v.denom%G
    if not b:return 'pole'
    # Solve 1/(a+bz) by its Galois conjugate in Q[sqrt(33)].
    d0=b.get((0,),0);d1=b.get((1,),0)
    bconj=r(d0)-r.gens[0]*d1;u=(a*bconj)%G
    return str(K(u)/(d0*d0-33*d1*d1))
if __name__=='__main__':
    H=[[height(p) if i==j else (height(add(p,q))-height(p)-height(q))/2 for j,q in enumerate(P)] for i,p in enumerate(P)]
    print('heights',[[str(v) for v in row] for row in H],flush=True)
    for i,p in enumerate(P):
        u,v=mul(p,4)
        print('Ga image',i,rem(t*t*u/v),flush=True)
