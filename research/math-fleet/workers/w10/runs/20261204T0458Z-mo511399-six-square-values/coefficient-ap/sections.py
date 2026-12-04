import sympy as s
from pathlib import Path
u=s.symbols('u')
def add(p,q,a):
    if p is None:return q
    if q is None:return p
    x,y=p;z,w=q
    A=sum(a);B=sum(a[i]*a[j] for i in range(3) for j in range(i));C=s.prod(a)
    if x==z:
        if s.cancel(w+y)==0:return None
        m=s.factor((3*C*x*x+2*B*x+A)/(2*y))
    else:m=s.factor((w-y)/(z-x))
    t=s.factor((m*m-B)/C-x-z)
    return t,s.factor(m*(x-t)-y)
def x3plus2(a,p,q):
    r=add(p,add(p,p,a),a);return add(r,add(q,q,a),a)[0]
if __name__=='__main__':
    a=[(4*u*u-1)/7,(18*u*u-1)/7,(32*u*u-1)/7];p=(s.Integer(0),s.Integer(1));q=(s.Integer(7),48*u**3)
    x=x3plus2(a,p,q)
    print('new',x,'at3',x.subs(u,3))
    a=[(5*u*u-1)/4,(25*u*u-1)/4,(45*u*u-1)/4]
    print('old',add(p,add(p,p,a),a)[0])
