"""Finite prime checks on the four signed infinite points of the length-six curves."""
from fractions import Fraction as F
from math import gcd
import json

def model(a,b):
    return [-8*a*b,5*a*a*b*b,a*a*b*b*(9*b*b+32*a*b+9*a*a)]

def cubic_mod(p,a,b,c,x):
    return (x**3+a*x*x+b*x+c)%p

def plus(A,B,p,a2):
    if A is None: return B
    if B is None: return A
    x,y=A
    u,v=B
    if x==u and (y+v)%p==0: return None
    num,den=(3*x*x+2*a2*x+curve_a4,2*y) if A==B else (v-y,u-x)
    m=(num*pow(den,-1,p))%p
    z=(m*m-a2-x-u)%p
    return (z,(m*(x-z)-y)%p)

def times(A,n,p,a2):
    R=None
    while n:
        if n&1: R=plus(R,A,p,a2)
        A=plus(A,A,p,a2); n//=2
    return R

def finite(a,b):
    global curve_a4
    a2,curve_a4,a6=model(a,b)
    r=F(b,a)
    def P(x,y,p):
        def red(z):return z.numerator*pow(z.denominator,-1,p)%p
        z=(red(a*a*x),red(a**3*y))
        assert (z[1]**2-cubic_mod(p,a2,curve_a4,a6,z[0]))%p==0
        return z
    def quartic(l,h,p):
        x=(2*r*(h+r)+3*r*l)/l**2
        y=((x*x-4*r*r)*l-3*r*x-6*r**3)/(2*r)
        return P(x,y,p)
    trace=None
    split=[]
    for p in range(5,450):
        if any(p%d==0 for d in range(2,1+int(p**0.5))) or a*b*(a-b)%p==0:continue
        if any(cubic_mod(p,a2,curve_a4,a6,x)==0 and (3*x*x+2*a2*x+curve_a4)%p==0 for x in range(p)):continue
        card=1+sum(1+(0 if v==0 else 1 if pow(v,(p-1)//2,p)==1 else -1) for x in range(p) for v in [cubic_mod(p,a2,curve_a4,a6,x)])
        bx=F(9,4)+8*r
        B=P(bx,-3*bx/2-3*r*r,p)
        R=quartic(r,2*(r*r-r),p)
        Tr=plus(times(B,2,p,a2),(R[0],-R[1]%p),p,a2)
        assert times(Tr,card,p,a2) is None
        if trace is None and card%3==0:
            V=times(Tr,card//3,p,a2)
            if V is not None:
                trace=dict(prime=p,order=card,trace=Tr,reduced_multiple=V)
        roots=[F(l) for l in range(1,p) if (l**3*a-b)%p==0]
        if len(roots)!=3:continue
        pts=[quartic(l,2*(l*l-r),p) for l in roots]
        assert plus(plus(pts[0],pts[1],p,a2),pts[2],p,a2)==Tr
        if len(split)<4:
            X=plus(pts[0],(pts[1][0],-pts[1][1]%p),p,a2)
            split.append(dict(prime=p,order=card,roots=list(map(int,roots)),points=pts,difference=X))
        if trace is not None and len(split)==4:break
    g=gcd(*(s['order'] for s in split))
    for s in split:s['multiple']=times(s['difference'],g,s['prime'],a2)
    assert any(s['multiple'] is not None for s in split)
    return dict(a=a,b=b,model=model(a,b),trace_witness=trace,split_witnesses=split,gcd_of_orders=g)
if __name__=='__main__':print(json.dumps([finite(a,b) for a,b in [(1,2),(2,5),(1,5),(1,10)]],indent=2))
