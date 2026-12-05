"""Independent affine ECPP certificate verifier, with exact integer inequalities."""
import ast
from math import gcd
from pathlib import Path
import sys

def prime64(n):
    assert 2 <= n < 2**64
    if n%2 == 0: return n==2
    d=n-1
    e=0
    while d%2==0:
        e+=1
        d//=2
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0: continue
        h=pow(a,d,n)
        if h in (1,n-1): continue
        for _ in range(1,e):
            h=h*h%n
            if h==n-1: break
        else: return False
    return True

def mul(n,a,k,P):
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P
        X,Y=Q
        if x==X and (y+Y)%n==0: return None
        if x==X:
            assert y==Y
            num,den=3*x*x+a,2*y
        else:
            num,den=Y-y,X-x
        assert gcd(den,n)==1
        slope=num*pow(den,-1,n)%n
        x3=(slope*slope-x-X)%n
        return (x3,(slope*(x-x3)-y)%n)
    acc=None
    while k:
        if k&1: acc=add(acc,P)
        k//=2
        if k: P=add(P,P)
    return acc

def verify(N,C):
    expected=N
    for n,t,s,a,P in C:
        assert n==expected and n>3 and gcd(n,6)==1 and s>0 and t*t<4*n
        m=n+1-t
        assert m%s==0
        q=m//s
        # Exactly q>(n^(1/4)+1)^2, using two sign-preserving squarings.
        assert (q-1)**2>n and ((q-1)**2+n)**2>4*(q+1)**2*n
        x,y=P
        b=(y*y-x**3-a*x)%n
        assert gcd(4*a**3+27*b*b,n)==1
        R=mul(n,a,s,(x%n,y%n))
        assert R is not None and mul(n,a,q,R) is None
        expected=q
    assert prime64(expected)

def main():
    import json
    expected=set(json.loads(Path("five-prime-odd-search-summary.json").read_text())["large_factors_to_certify"])
    verified=set()
    for line in Path(sys.argv[1]).read_text().splitlines():
        if not line.startswith("["): continue
        n,C=ast.literal_eval(line)
        verify(n,C)
        verified.add(str(n))
        print("Certified",n,"with",len(C),"elliptic steps")
    assert verified==expected
    print("All five large characteristics certified by independent affine elliptic arithmetic.")
if __name__=="__main__":
    main()
