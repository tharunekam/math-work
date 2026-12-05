from math import gcd,prod
from sympy import factorint,primerange
import json
import sys

def mulfield(u,v,p):
    x,y=u;z,w=v
    return ((x*z+13*y*w)%p,(x*w+y*z)%p)
def power(u,n,p):
    v=(1,0)
    while n:
        if n&1:v=mulfield(u,v,p)
        u=mulfield(u,u,p);n//=2
    return v
def multiply(P,n,roots,p):
    A=-sum(roots);B=roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2]
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;z,w=Q
        if x==z:
            if (y+w)%p==0:return None
            m=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
        else:m=(w-y)*pow(z-x,-1,p)%p
        h=(m*m-A-x-z)%p
        return h,(m*(x-h)-y)%p
    V=None
    while n:
        if n&1:V=add(V,P)
        P=add(P,P);n//=2
    return V
def certify(m,j):
    needed={q for q in factorint(m) if q!=2}
    order=0;rows=[];tor=[];divs=[]
    for p in primerange(5,4000):
        if p==13:continue
        half=pow(2,-1,p);seed=mulfield((4,1),power((11*half%p,3*half%p),j,p),p)
        squares={i*i%p for i in range(1,p)}
        for s in range(p):
            d=(1-13*s*s)%p
            if not d:continue
            di=pow(d,-1,p)
            v=((1+13*s*s)*di%p,2*s*di%p)
            T,_=mulfield(seed,power(v,m,p),p)
            b=(T-4)*pow(12,-1,p)%p;c=(144*b**3+144*b*b+45*b+4)%p
            e=tuple(-w%p for w in [4*b,4*c,b*c])
            if len(set(e))!=3:continue
            n=p+1+sum(1 if w in squares else -1 if w else 0 for w in (prod(x-z for z in e)%p for x in range(p)))
            P=(0,4*b*c%p)
            if gcd(order,n)!=order:
                order=gcd(order,n);tor.append([int(p),s,n])
            for l in list(needed):
                if n%l==0:
                    Q=multiply(P,n//l,e,p)
                    if Q is not None:divs.append([int(l),int(p),s,n,list(Q)]);needed.remove(l)
            if not needed and order==4:return dict(m=m,j=j,torsion=tor,primitivity=divs)
    raise ValueError((m,j,needed,order))
if __name__=='__main__':
    for m in range(1,int(sys.argv[1])+1):
        for j in range(m):print(json.dumps(certify(m,j),separators=(',',':')))
