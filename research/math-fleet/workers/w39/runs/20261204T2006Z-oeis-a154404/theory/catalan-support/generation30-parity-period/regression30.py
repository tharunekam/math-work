"""Exhaustive finite regression of parity-refined hit and lift bounds."""
from math import gcd,lcm,isqrt
from collections import Counter
import json

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a,b

def period(p):
    a,b=0,1
    for P in range(1,2*(p*p-1)+1):
        a,b=b,(a+b)%p
        if (a,b)==(0,1):return P
    raise AssertionError(p)

def primes(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]

samples=fibres=double_fibres=global_doubles=0
for p in primes(1000):
    P=period(p)
    for m in (1,2,3,6):
        Q=P//gcd(P,m)
        c=Counter(fib(m*u,p)[0] for u in range(Q) if gcd(u,Q)==1)
        if p!=5:
            # The odd case has Q even; for m even with Q odd lift each unit to an odd unit.
            assert max(c.values())<=(1 if m%2==0 and Q%4 else 2)
        global_doubles+=sum(v==2 for v in c.values())
        for ell in primes(Q):
            if Q%ell:continue
            L=lcm(6,Q//ell)
            if L%Q==0:continue
            for u in range(L):
                if gcd(u,L)!=1:continue
                vs=[fib(m*(u+j*L),p)[0] for j in range(ell) if gcd(u+j*L,ell*L)==1]
                cap=1 if p==5 or Q!=(2*ell if m%2 else 4*ell) else 2
                assert max(Counter(vs).values())<=cap,(p,m,Q,ell,L,u)
                samples+=len(vs);fibres+=1;double_fibres+=max(Counter(vs).values())==2
core=[3,7,19,17,23,107,47,1103,1087,4481];G=[5,61,181]
q={p:period(p)//gcd(period(p),3) for p in core+G}
T=lcm(6,*q.values());ell=5;L=T//ell;N=ell-1
assert T==1920 and L%6==0 and all(L%q[p]==0 for p in core) and all(L%q[p]!=0 for p in G)
old=[sum(1 if p==5 or 4*ell%(q[p]//d) else 2 for p in G) for d in (1,2)]
new=[len(G)+sum(p!=5 and q[p]==v*ell for p in G) for v in (2,8)]
assert old==[4,4] and new==[3,3] and max(new)<N
print(json.dumps(dict(primes=len(primes(1000)),fibres=fibres,samples=samples,double_fibres=double_fibres,global_doubles=global_doubles,example=dict(core=core,group=G,q=q,T=T,L=L,N=N,old=old,new=new)),sort_keys=True))
