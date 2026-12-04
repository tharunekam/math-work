from fractions import Fraction as Q
from math import gcd, lcm, isqrt, prod
import sympy as S
from functools import reduce
import json
T=S.symbols('T')

def iroot(n,e):
    lo,hi=0,1
    while hi**e<=n: hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**e<=n: lo=mid
        else: hi=mid
    return lo

def power_cases(k):
    N=lcm(*range(1,k+1))//k
    div=S.divisors(N)
    out={}
    for e in S.factorint(k):
        for b in div:
            u=iroot(b,e)
            if u**e!=b: continue
            for a in S.divisors(N//b):
                if a>=b or gcd(a,b)!=1:continue
                v=iroot(a,e)
                if v**e==a:out[a,b]=(int(e),int(u),int(v))
    return out

def poly_data(k,e):
    F=S.Poly(prod(T-(k+1-2*i) for i in range(1,k+1)),T,domain=S.QQ)
    d=k//e
    # Formal polynomial part of the positive real e-th root at infinity.
    H=S.Poly(T**d,T,domain=S.QQ)
    for j in range(1,d+1):
        c=(F-H**e).nth(k-j)/e
        H+=S.Poly(c*T**(d-j),T,domain=S.QQ)
    R=F-H**e
    assert not R.is_zero and R.degree()<=k-d-1
    D=lcm(*(int(c.q) for c in H.all_coeffs()))
    C=sum(abs(c) for c in H.all_coeffs()[1:])
    A=F.diff()*H-e*F*H.diff()
    assert not A.is_zero
    # For T>1+sum(|lower coeffs|)/|leading coeff| derivative has fixed nonzero sign.
    B=1+sum(abs(c) for c in A.all_coeffs()[1:])/abs(A.LC())
    return F,H,R,D,C,B

def cutoff(k,e,u,v):
    F,H,R,D,C,B=poly_data(k,e)
    E=D*(u+v)*2**(e-1)*sum(abs(c) for c in R.all_coeffs())
    # For x>B and x>2C and x>E and x>=k+1 no solutions.
    return int(S.floor(max(k+1,2*C,B,E))), F,H,R,D,C,B,E

def main():
    rows=[]
    for k in range(3,31):
      for (a,b),(e,u,v) in power_cases(k).items():
        cap,F,H,R,D,C,B,E=cutoff(k,e,u,v)
        rows.append(dict(k=k,a=a,b=b,e=e,u=u,v=v,cap=cap,H=str(H.as_expr()),R=str(R.as_expr()),D=D,C=str(C),B=str(B),E=str(E)))
    print(json.dumps(rows,indent=2))
if __name__=='__main__': main()
