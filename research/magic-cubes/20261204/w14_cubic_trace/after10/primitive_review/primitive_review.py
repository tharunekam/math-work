"""Independent integer sieve for the small-height end of the EIS repair."""
from math import gcd,isqrt,prod
from fractions import Fraction
from collections import Counter
import numpy as np

def pf(n):
    out={};q=2
    while q*q<=n:
        while n%q==0:
            out[q]=out.get(q,0)+1;n//=q
        q+=1
    if n>1:out[n]=1
    return out
def W(m): return 2**21*3**26*7**3*m**8
def finite_bound(m):
    p=pf(m)
    if max(p.values())>2: return None
    exc=(m%9 in (2,7) and any(i%6==1 for i in p))
    # 108*858 times [lower bound - log W/858]
    if m**3432>2**3432*3**((9 if exc else 3)*858)*W(m)**108: return None
    M=m//9 if m%9==0 else m
    cap=W(m)*M**572*3**1287
    a,b=0,1
    while b**429<=cap:b*=2
    while b>a+1:
        z=(b+a)//2
        if z**429<=cap:a=z
        else:b=z
    return a,M,(3 if m%9==0 else 27)*M*M
def cases():
    for n in range(13,64):
        pr=list(pf(n));k=2*(n*n-sum((n//p)**2 for p in pr));N=prod(p for p in pr if p>3)**3*2**(6*len(pr)+9)*3**(9*len(pr)+8)
        assert 4*len(pr)*286<=8*k and N**286<=W(1)**k
    m=1024;assert m**3432>2**3432*3**(9*858)*W(m)**108
    out={}
    for m in range(2,1024):
        z=finite_bound(m)
        if z is not None: out[m]=z
    return out
def enumerate_points(m,A,M,K):
    # 4*A^3 and K*b^6 each fit signed int64 in every retained case.
    assert 4*A**3<2**63
    base=np.arange(1,A+1,dtype=np.int64)
    cubes=4*base*base*base
    points=[]
    b=1
    moduli=(64,63,65,187,97)
    square={n:np.zeros(n,dtype=bool) for n in moduli}
    for n,mk in square.items():
        for u in range(n):mk[u*u%n]=True
    while K*b**6<=4*A**3:
        sb=K*b**6
        idx=base[cubes>=sb]
        for q in moduli:
            idx=idx[square[q][(cubes[idx-1]-sb)%q]]
        for a0 in idx:
            a=int(a0)
            if gcd(a,b)!=1:continue
            z=4*a**3-sb
            if isqrt(z)**2==z:points.append((a,b,isqrt(z)))
        b+=1
    return points
def mul2x(x,K):
    return (x**4+2*K*x)/(4*x**3-K)
def check_points(rows):
    count=Counter();num=0;size=0
    for m,(A,M,K) in sorted(rows.items()):
        for a,b,y in enumerate_points(m,A,M,K):
            num+=1;size=max(size,a)
            if y==0:
                count['2-torsion']+=1;continue
            x=Fraction(a,b*b)
            for j in range(4):
                k=2**j
                if x.numerator**429>W(m)**(k*k)*M**572*3**1287:
                    count[k]+=1;break
                x=mul2x(x,K)
            else:raise AssertionError((m,a,b,y))
    return num,size,count
if __name__=='__main__':
    rows=cases()
    print('small twists',len(rows),'largest m',max(rows),'largest numerator cutoff',max(a for a,M,K in rows.values()),flush=True)
    n,x,by=check_points(rows)
    print('rational abscissas',n,'largest abscissa numerator',x,'exclusions by exact multiplier',dict(by))
