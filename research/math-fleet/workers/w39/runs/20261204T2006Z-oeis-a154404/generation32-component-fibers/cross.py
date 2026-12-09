"""Independent check: sieve primality, doubling periods and CRT product counts."""
from collections import Counter
from fractions import Fraction as F
from math import gcd,isqrt,lcm
import json
C=[3,5,11,17,19,31,41,61,107,181]
D=[541,2521,109441]
A={383:768,5662847:768,6803327:768,19073614849:768,3023:864,19009:864,447901921:864,48265838239823:864}
B={251:250,751:750,2251:750,9001:1500,169501:1500,401:200,570601:200,601:600}
M=isqrt(max(A|B))+1
s=bytearray(b'\x01')*(M+1);s[:2]=b'\0\0'
for i in range(2,isqrt(M)+1):
    if s[i]:s[i*i::i]=b'\0'*((M-i*i)//i+1)
primes=[i for i,v in enumerate(s) if v]

def fib(n,p):
    if n==0:return (0,1)
    a,b=fib(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
    return (d,(c+d)%p) if n%2 else (c,d)

def order(p):
    if p==5:return 20
    bound=p-1 if pow(5,(p-1)//2,p)==1 else 2*(p+1)
    ds=sorted({d for i in range(1,isqrt(bound)+1) if bound%i==0 for d in (i,bound//i)})
    return next(d for d in ds if fib(d,p)==(0,1))

P={}
for p in C+D+list(A)+list(B):
    assert all(p%q for q in primes if q*q<=p)
    if p in A or p in B:
        n=(A|B)[p]
        assert fib(n,p)==(0,1)
        assert all(fib(n//q,p)!=(0,1) for q in primes if q<=n and n%q==0)
        P[p]=n
    else:P[p]=order(p)

result=[];sample=0
for m0,core in ((3,C),(1,C+D)):
    L=lcm(6,*(P[p]//gcd(P[p],m0) for p in core))
    for m in (m0,2*m0):
        q={p:P[p]//gcd(P[p],m) for p in A|B}
        LA=lcm(L,*(q[p] for p in A));LB=lcm(L,*(q[p] for p in B));T=lcm(LA,LB)
        assert gcd(LA,LB)==L
        # Every compatible pair occurs once: map U(T) to the two unit components.
        ca=Counter(u%L for u in range(LA) if gcd(u,LA)==1)
        cb=Counter(u%L for u in range(LB) if gcd(u,LB)==1)
        ct=Counter();pairs=set()
        for u in range(T):
            if gcd(u,T)!=1:continue
            pair=u%LA,u%LB
            assert pair not in pairs
            pairs.add(pair);ct[u%L]+=1
        assert all(ct[u]==ca[u]*cb[u] for u in ct)
        assert set(ct)==set(ca)==set(cb)
        sample+=len(pairs)
        budgets=[]
        for G in (A,B):
            total=F()
            for p in G:
                n=q[p];d=gcd(n,L);by=Counter()
                for u in range(n):
                    if gcd(u,n)==1:by[u%d,fib(m*u,p)[0]]+=1
                assert all(v==1 and value!=0 for (u,value),v in by.items())
                counts=Counter(u for u,value in by)
                assert len(set(counts.values()))==1
                total+=F(1,next(iter(counts.values())))
            assert total<1;budgets.append(str(total))
        assert budgets==(['11/24','4/5'] if m==m0 else ['11/12','4/5'])
        result.append(dict(m=m,L=L,LA=LA,LB=LB,T=T,crt_pairs=len(pairs),budgets=budgets))
print(json.dumps(dict(crt_pairs=sample,examples=result,root_proved=False),indent=2))
