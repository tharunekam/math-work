"""Abscissas of elliptic sections in x for a variable triple parameter t."""
from sympy.polys.fields import field
from sympy import QQ
K,t=field('t',QQ)
A=t*(t-1)**2
B=t+(t+1)*(t-1)**2
C=1+t+(t-1)**2
def rhs(x):return ((A*x+B)*x+C)*x+1
def neg(p):return None if p is None else (p[0],-p[1])
def add(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;u,z=q
    if x==u:
        if y==-z:return None
        m=(3*A*x**2+2*B*x+C)/(2*y)
    else:m=(z-y)/(u-x)
    x3=(m**2-B)/A-x-u
    return x3,-y-m*(x3-x)
P=(K.zero,K.one)
Q=(t-3,(t-2)*(t*t-3*t+1))
R=(t/4-1,(t/4)*(t/2-1)*(t-3))
T=[None]+[(x,K.zero) for x in [-K.one,-1/t,-1/(t-1)**2]]
for p in [P,Q,R]+T[1:]:assert p[1]**2==rhs(p[0]),str(p)
if __name__=='__main__':
    W={'P':P,'Q':Q,'R':R}
    for n,p in W.items():
        for m,q in W.items():
            for e in (0,1):
                for i,T0 in enumerate(T):
                    res=add(add(p,neg(q) if e else q),T0)
                    for z,h in W.items():
                        if res in [h,neg(h)]:
                            print(n,m,(-1)**e,i,'=', '+' if res==h else '-',z)
    print('2P',add(P,P))
