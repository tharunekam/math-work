"""Enumerate the exact odd-power norm-three branch for every multiple-of-three n at a fixed index."""
from math import gcd,isqrt,prod
import json,sys
from sympy import factorint
sys.set_int_max_str_digits(0)

def S(n,m):
    h0,h1=1,4*n*n//3-3
    if m==0:return h0
    tr=4*n*n//3-2
    for j in range(1,m):h0,h1=h1,tr*h1-h0
    return h1

def rows(m):
    G=(3**m-1)*(3**(m+1)-1)
    fac={}
    for t in [8,3**m-1,3**(m+1)-1]:
        for p,e in factorint(t).items():fac[int(p)]=fac.get(p,0)+e
    ns=[];fs=sorted(fac.items(),reverse=True);bound=isqrt(8*G+4)-2
    def generate(i,q):
        if i==len(fs):yield q;return
        p,e=fs[i]
        for k in range(e+1):
            if q>bound:break
            yield from generate(i+1,q)
            q*=p
    for d in generate(0,1):
        n=d+2
        if n%3 or n<3 or 8*G%(n+2) or 8*G%(n*n-4):continue
        ns.append(n)
    results=[]
    for n in sorted(ns):
        R=S(n,m)-1
        for a in [1,2,4,8]:
            if any(t%a for t in [n*(n-2),n*n-4,n*(n+2)]):continue
            b,rem=divmod(a*R,n*n-4)
            if rem or b<=a:continue
            K=n*(n*n-4)//a;T=n+K*b;z=isqrt((T*T-3)//(n*n-3))
            assert T*T-(n*n-3)*z*z==3
            c=K*K*b**3+3*n*K*b*b+(3*n*n-3)*b+a
            us=[n*(n-2)//a,(n*n-4)//a,n*(n+2)//a,(T*T+n*T+n*n-4)//a]
            assert len(set(us))==4
            results.append([n,a,str(b),str(c),list(map(str,us))])
    return dict(index=m,divisors=prod(e+1 for e in fac.values()),candidateN=len(ns),models=results)
if __name__=='__main__':
    for m in range(int(sys.argv[1]),int(sys.argv[2])+1):
        print(json.dumps(rows(m),separators=(',',':')),flush=True)
