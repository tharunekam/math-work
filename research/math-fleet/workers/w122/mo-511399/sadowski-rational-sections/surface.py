from sympy.polys.fields import field
from sympy import QQ
import sympy as S
K,t=field('t',QQ)
b=12*t+7;c=12*t*t+19*t+8
A=b*c;B=b+c+A;C=1+b+c
def rhs(x):return ((A*x+B)*x+C)*x+1
def neg(p):return None if p is None else (p[0],-p[1])
def add(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;u,z=q
    if x==u:
        if y==-z:return None
        m=(3*A*x*x+2*B*x+C)/(2*y)
    else:m=(z-y)/(u-x)
    v=(m*m-B)/A-x-u
    return v,-y-m*(v-x)
def signed_root(x):
    n=K(rhs(x));assert len(n.denom)==1 and n.denom.LC==1
    # Reconstruct the positive-leading polynomial from the squarefree factorization.
    r,fs=n.numer.factor_list();assert r>=0
    m=K(S.integer_nthroot(int(r),2)[0]);assert m*m==r
    for f,e in fs:
        assert e%2==0;m*=K(f)**(e//2)
    assert m*m==n
    return m
xs=[K.zero,t,4*t+1,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
P=[(x,signed_root(x)) for x in xs]
T=[None]+[(x,K.zero) for x in (-K.one,-1/b,-1/c)]
def mul(p,n):
    if n<0:return neg(mul(p,-n))
    if n==0:return None
    q=mul(p,n//2);r=add(q,q)
    return add(r,p) if n%2 else r
if __name__=='__main__':
    for x,y in P:print(str(x),str(y))
    for i,p in enumerate(P):
        for j,q in enumerate(P):
            for sign in (-1,1):
                for e,tau in enumerate(T):
                    r=add(add(p,q if sign==1 else neg(q)),tau)
                    if r is None:continue
                    for k,h in enumerate(P):
                        if r[0]==h[0]:print(i,j,sign,e,'=',k,1 if r[1]==h[1] else -1)
