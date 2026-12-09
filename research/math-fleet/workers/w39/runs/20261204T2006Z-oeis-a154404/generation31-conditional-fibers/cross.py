"""Separate Lucas / fast-doubling / direct conditional count replay."""
from fractions import Fraction
from math import gcd,lcm,prod
from collections import Counter
from sympy import factorint
import json
cores=[(3,5,11,17,19,31,41,61,107,181),(3,5,11,17,19,31,41,61,107,181,541,2521,109441)]
tail={383:768,5662847:768,6803327:768,19073614849:768,3023:864,19009:864,447901921:864,48265838239823:864}
period={3:8,5:20,11:10,17:36,19:18,31:30,41:40,61:60,107:72,181:90,541:90,2521:120,109441:180,**tail}
proofs={2}
def certify(p):
    if p in proofs:return
    f={int(q):int(e) for q,e in factorint(p-1).items()}
    assert prod(q**e for q,e in f.items())==p-1 and all(1<q<p and e>0 for q,e in f.items())
    for q in f:certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in f):break
    else:raise AssertionError(p)
    proofs.add(p)
def fib(n,p):
    if not n:return 0,1
    a,b=fib(n//2,p);x=a*(2*b-a)%p;y=(a*a+b*b)%p
    return (y,(x+y)%p) if n%2 else (x,y)
def phi(n):
    f=factorint(n)
    assert prod(int(q)**int(e) for q,e in f.items())==n
    return prod((int(q)-1)*int(q)**(int(e)-1) for q,e in f.items())
for p,P in period.items():
    certify(p)
    assert fib(P,p)==(0,1)
    assert all(fib(P//int(q),p)!=(0,1) for q in factorint(P))
rows=[]
for m0,core in zip((3,1),cores):
    L=lcm(6,*(period[p]//gcd(period[p],m0) for p in core))
    for m in (m0,2*m0):
        count=0;budget=Fraction(0);fibers=0
        for p,P in tail.items():
            Q=P//gcd(P,m);d=gcd(Q,L);N=phi(Q)//phi(d);maximum=0
            for a in range(d):
                if gcd(a,d)!=1:continue
                v=[fib(m*u,p)[0] for u in range(a,Q,d) if gcd(u,Q)==1]
                assert len(v)==N and 0 not in v
                maximum=max(maximum,max(Counter(v).values()));count+=len(v);fibers+=1
            assert maximum==1
            budget+=Fraction(maximum,N)
        assert budget==Fraction(11,24)*(1 if m==m0 else 2)
        rows.append(dict(m=m,L=L,samples=count,fibers=fibers,budget=str(budget)))
print(json.dumps(dict(certified_primes=len(proofs),rows=rows,root_proved=False),indent=2))
