from itertools import product
from math import gcd, isqrt
import json

def factor(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0:
                e+=1; n//=d
            out.append((d,e))
        d+=1
    if n>1: out.append((n,1))
    return out

def params(q,mode):
    hgt=isqrt(q**3)
    a=1
    if mode=='split_content':
        for p in (5,13,17,29,37):
            if a*p<=hgt: a*=p
    b=hgt+(hgt%2)
    while True:
        P=a*a+b*b
        fs=factor(P)
        if gcd(a,b)==1 and P>2*(q-1)**2 and len(fs)>=2 and all(p%4==1 and e==1 for p,e in fs):
            return a,b,fs
        b+=2

def trial(q,h,mode):
    a,b,fs=params(q,mode); P=a*a+b*b; l=q-h+1
    def emb(x,y,e,f): return (2*a*x+a*e+b*f,2*a*y+a*f-b*e)
    A=[]; B=[]
    for x,y,e,f in product(range(l),range(l),range(h),range(h)):
        (B if (e+f)%2 else A).append(emb(x,y,e,f))
    n=len(A); assert n==len(B)==l*l*h*h//2 and len(set(A+B))==2*n
    V=set(); W=0
    for x,y,e,f in product(range(1-l,l),range(1-l,l),range(1-h,h),range(1-h,h)):
        if (e+f)%2:
            V.add(emb(x,y,e,f)); W+=1
    S={x*x+y*y for x,y in V}; assert min(S)>0 and gcd(*S)==1
    side=l*h
    G={x*x+y*y for x,y in product(range(1-side,side),repeat=2) if (x+y)%2}
    assert P in S and (3*a)**2+b*b in S and gcd(P,(3*a)**2+b*b)==1
    direct=q<=12
    if direct:
        assert S=={(x-u)**2+(y-v)**2 for x,y in A for u,v in B}
    cx,cy=emb(l-1,l-1,h-1,h-1)
    radius4=max((2*x-cx)**2+(2*y-cy)**2 for x,y in A+B)
    return dict(q=q,h=h,mode=mode,a=a,b=b,P=P,prime_factors=[p for p,e in fs],n=n,word_count=W,V=len(V),K=len(S),gridK=len(G),radius4=radius4,subperiod=radius4<4*P*P,content_primes=[p for p,e in factor(a)],direct=direct)

if __name__=='__main__':
    print(json.dumps([trial(q,h,mode) for q in (8,12,16,24,32,48) for h in (2,4,6) if h<q for mode in ('primitive','split_content')],separators=(',',':')))
