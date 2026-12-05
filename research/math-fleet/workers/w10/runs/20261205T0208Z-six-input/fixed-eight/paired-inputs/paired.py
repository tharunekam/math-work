"""Divisor-complete coefficient search for a prescribed equal-leading-squareclass pair."""
from fractions import Fraction
from math import isqrt,prod
from sympy import factorint
import json
def kernel(x):
    return (1+x)*(1+8*x)
def square(n):
    return n>=0 and isqrt(n)**2==n
def positive_factors(factors):
    ds=[1]
    for p,e in factors.items():
        ds=[d*p**j for d in ds for j in range(e+1)]
    return sorted(ds)
def pair(x,y,factor_parts=None):
    f=Fraction(y*kernel(y),x*kernel(x))
    assert square(f.numerator) and square(f.denominator)
    p=isqrt(f.numerator);q=isqrt(f.denominator)
    D=q*q*kernel(y)*(y-x)//x
    assert D==p*p*kernel(x)*(1-x)-q*q*kernel(y)*(1-y)>0
    fac={}
    for v,e in (factor_parts if factor_parts else [(D,1)]):
        for k,j in factorint(v).items():
            # SymPy's deterministic MR range is sufficient for the frozen certificate.
            k=int(k);assert k<2**64
            fac[k]=fac.get(k,0)+j*e
    assert prod(k**e for k,e in fac.items())==D
    pairs=0;ords=0;params=[];hits=[];cs=[];stats={}
    for l in positive_factors(fac):
        r=D//l
        if r<=l:continue
        pairs+=1
        if (l+r)%(2*p) or (r-l)%(2*q):continue
        Y=(l+r)//(2*p);Z=(r-l)//(2*q);ords+=1
        v=Y*Y-kernel(x); d=kernel(x)*x
        if v<=0 or v%d:continue
        c=v//d
        assert Y*Y==kernel(x)*(c*x+1) and Z*Z==kernel(y)*(c*y+1)
        cs.append(c)
        if (c+1)%2 or not square((c+1)//2):continue
        t=isqrt((c+1)//2)
        if t<9 or not square(2*t*t+7):continue
        h=isqrt(2*t*t+7);z=(t*t-5)//4
        marks=[1,((h-t)//2)**2-1,z,((h+t)//2)**2-1,x,y]
        assert all(square(kernel(m)*(c*m+1)) and m>0 for m in marks)
        params.append(dict(t=t,h=h,marks=marks))
        if len(set(marks))==6:
            hits.append(dict(A=[1,8,c],X=marks,Y=[isqrt(kernel(m)*(c*m+1)) for m in marks]))
    return dict(x=x,y=y,p=p,q=q,D=D,factors=sorted(fac.items()),divisorPairs=pairs,integerOrdinatePairs=ords,integerC=cs,pellParameters=params,six=hits)
def from_seed(u,v,steps,unit=(3,2),d=2):
    for _ in range(steps):
        U,V=unit;u,v=U*u+d*V*v,V*u+U*v
    return u,v
if __name__=='__main__':
    rows=[]
    for U,V in [(2241,1584),from_seed(81,-36,6),from_seed(99,-54,11),from_seed(81,-36,14),from_seed(99,-54,19)]:
        x=(U-65)//128;K=V//4; assert U*U-2*V*V==3969 and U==128*x+65 and K*K==8*(64*x+1)*(x+1)
        q=Fraction(K,x+1).denominator
        row=pair(x,8*x,[(7,1),(q,2),(64*x+1,1),(8*x+1,1)])
        assert not square(8*x+1) and x%3==2
        rows.append(row)
    print(json.dumps(rows,separators=(',',':')))
