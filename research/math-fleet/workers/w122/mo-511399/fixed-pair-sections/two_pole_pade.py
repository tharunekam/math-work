"""Exact two-pole Padé reconstruction when at least one squarefree numerator is nonconstant."""
import gzip,json,sys
from itertools import product
from math import isqrt
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M
from flint.utils.flint_exceptions import DomainError

X=P([0,1]);one=P([1])

def inv_mod(p,m):
    d,x,_=p.xgcd(m)
    assert d.is_one()
    return x%m

def rational_sqrt(x):
    if x<0:return None
    a,b=int(x.numerator),int(x.denominator)
    n,d=isqrt(a),isqrt(b)
    return Q(n,d) if n*n==a and d*d==b else None

def classes(F,G,D,delta):
    y=(G*inv_mod(F,D))%D
    z=rational_sqrt(y[0]**2-delta*y[1]**2)
    if z is None:return []
    if y[0]+z==0:z=-z
    a=2*(y[0]+z)
    m=y+z
    assert a and (m*m-a*y)%D==0
    return [(a,m),(delta*a,(X*m)%D)]

def linear_null(cols,degree):
    r,n=M([[v[i] for v in cols] for i in range(degree)]).rref()
    if n==len(cols):return None
    piv=[]
    for i in range(n):piv.append(next(j for j in range(len(cols))if r[i,j]))
    j=next(i for i in range(len(cols))if i not in piv)
    out=[Q(0)]*len(cols);out[j]=1
    for i,k in enumerate(piv):out[k]=-r[i,j]
    return out

def square(p):
    if p.is_zero():return True
    if p.leading_coefficient()<0 or p.degree()%2:return False
    try:q=p.sqrt()
    except (ValueError,ArithmeticError,DomainError):return False
    return q*q==p

def solve(a,b,u,v):
    delta=u*v;D=X*X-delta;C=u+v-2*X
    ca=C-a*D;cb=C-b*D
    fa=ca/ca.leading_coefficient();fb=cb/cb.leading_coefficient()
    counts={};hits={}
    for F,G in [(fa,fb),(fa,one),(one,fb)]:
        for rho,w0 in classes(F,G,D,delta):
            for sign in [-1,1]:
                w=w0*sign;H=one
                for h in range(1,13):
                    H*=D
                    # Newton lift after increasing the modulus by one power.
                    A=F*w*w-rho*G
                    if A%H!=0:w=(w-A*inv_mod(2*F*w,H))%H
                    assert (F*w*w-rho*G)%H==0
                    if h%2==0:continue
                    da=h-(F.degree()+1)//2; db=h-(G.degree()+1)//2
                    cols=[X**i for i in range(da+1)]+[-(w*X**j)%H for j in range(db+1)]
                    n=linear_null(cols,2*h)
                    if n is None:continue
                    U,V=P(n[:da+1]),P(n[da+1:])
                    if U.is_zero() or V.is_zero():continue
                    g=U.gcd(V);U//=g;V//=g
                    lhs=F*U**2-rho*G*V**2
                    K,rem=divmod(lhs,H)
                    if not rem.is_zero() or K.degree()!=0 or not K[0]:continue
                    alpha=Q(b-a,b)/K[0];beta=rho*alpha*Q(b,a)
                    N=(alpha*F*U**2-H)/a
                    if (N%D).is_zero():continue
                    assert H+b*N==beta*G*V**2
                    key=(h,tuple(map(str,N.coeffs())))
                    if key in counts:continue
                    counts[key]=[F.degree(),G.degree()]
                    Z=alpha*beta*F*G*(H*D+C*N)
                    if square(Z):
                        # Pole order is fixed by gcd(N,D)=1 and h>0.
                        hits[key]=counts[key]
    return dict(testCounts={str(h):sum(H==h for H,N in counts) for h in range(1,12,2)},
        sections=[[h,n,ind] for (h,n),ind in hits.items()])

if __name__=="__main__":
    for fname in sys.argv[1:]:
        for i,line in enumerate(gzip.open(fname,'rt')):
            r=json.loads(line)
            if not r['rankUpper']:continue
            assert r['classes']==[1,1]
            print(json.dumps([fname,i,solve(*r['abcuv'])],separators=(',',':')),flush=True)
