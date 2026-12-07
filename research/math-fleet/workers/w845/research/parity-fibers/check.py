"""Independent exact coefficient-factor and quotient enumeration."""
from collections import Counter
from math import gcd
from pathlib import Path

here=Path(__file__).resolve().parent
H=53
D=[1]+[0]*H
for w in range(1,10):
    for n in range(H,w-1,-1):D[n]-=D[n-w]
parity=[1]
for n in range(1,H+1):parity.append(sum(D[i]*parity[n-i] for i in range(1,n+1))%2)
def factor_test(k,c):
    f=[0]*(H+1);f[0]=f[1]=1
    if k:f[2*k]=c;f[2*k+1]=-c
    best=0
    def walk(n,a):
        nonlocal best
        options=(1,-1) if parity[n] else (0,)
        if gcd(n,210)==1:
            if a[n] not in options:return
            best=max(n,best)
            if n<H:walk(n+1,a)
            return
        for s in options:
            m=s-a[n];b=a[:]
            for i in range(n,H+1):b[i]+=m*a[i-n]
            best=max(n,best)
            if n<H:walk(n+1,b)
    walk(1,f);return best
assert factor_test(0,0)==42
rows=[list(map(int,l.split())) for l in (here/'templates.txt').read_text().splitlines()]
assert len(rows)==21
for k,v,w in rows:
    assert (v,w)==(factor_test(k,-1),factor_test(k,1))
assert max(max(v,w) for k,v,w in rows)==52
print("constant template through 42, 42 signed templates checked, maximum 52")
for m in range(1,9):
    count=Counter()
    for mask in range(1<<(2*m)):
        A=[1]+[1-2*((mask>>j)&1) for j in range(m)]
        B=[1]+[1-2*((mask>>(m+j))&1) for j in range(m)]
        Q=[]
        for n in range(m+1):Q.append(B[n]-sum(A[i]*Q[n-i] for i in range(1,n+1)))
        count[tuple(Q)]+=1
    maxima=[0]*(m+1)
    for q,val in count.items():
        k=next((j for j in range(1,m+1) if q[j]),0)
        maxima[k]=max(maxima[k],val)
    assert maxima[0]==1<<m
    for k in range(1,m+1):
        B=sum(i//k%2==0 for i in range(1,m+1))
        assert maxima[k]==1<<B
    print("paired degree",m,"sharp fibers",maxima[1:])
for k in range(1,22):
    L=27+k
    max_branches=k*(L//(2*k))+min(k,L%(2*k))
    assert L<=48 and max_branches<=27
