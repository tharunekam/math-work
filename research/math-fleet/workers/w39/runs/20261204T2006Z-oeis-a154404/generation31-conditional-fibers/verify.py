"""Direct integer regression for generation-31 conditional fiber theorem."""
from collections import Counter
from fractions import Fraction as F
from math import gcd,lcm,isqrt
import json

CORE=(3,5,11,17,19,31,41,61,107,181)
EXTRA=(541,2521,109441)
TAIL={383:768,5662847:768,6803327:768,19073614849:768,
      3023:864,19009:864,447901921:864,48265838239823:864}

def prime(p):
    return p>=2 and (p==2 or p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2)))

def fibperiod(p):
    a,b=0,1;v=[]
    while True:
        v.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):return v

def divs(n):
    return sorted(d for d in range(1,n+1) if n%d==0)

def units(n):return [u for u in range(n) if gcd(u,n)==1]

def phi(n):return len(units(n))

def c(p,m,q,d,u):
    if p==5:return 2 if m%2 else 1
    if m%2:return 2 if 2%d==0 else 1
    return 2 if q%4==0 and (2*u-q//2)%d==0 else 1

fib={p:fibperiod(p) for p in range(3,252,2) if prime(p)}
for p,P in TAIL.items():
    assert prime(p)
    fib[p]=fibperiod(p)
    assert len(fib[p])==P
for p in CORE+EXTRA:
    assert prime(p)
    fib.setdefault(p,fibperiod(p))

# All possible compatible unit fibers: if 6|L, then gcd(Q,6)|d;
# conversely L=lcm(6,d) realizes every such divisor d of Q.
counts=Counter()
for p,v in fib.items():
    P=len(v)
    for m in (1,2,3,6):
        q=P//gcd(P,m);us=units(q)
        for d in divs(q):
            if d%gcd(q,6):continue
            assert gcd(q,lcm(6,d))==d
            by={u:Counter() for u in units(d)}
            for u in us:by[u%d][v[m*u%P]]+=1
            for u,hist in by.items():
                N=phi(q)//phi(d)
                assert sum(hist.values())==N
                assert hist[0]==0
                assert max(hist.values())<=min(c(p,m,q,d,u),N)
                counts['fibers']+=1;counts['samples']+=N
                if c(p,m,q,d,u)==1:counts['one_hit_fibers']+=1

# Independently enumerate the finite CRT projection, including noncoprime
# factors and additional prime powers, then check equal compatible fiber mass.
for L in range(6,121,6):
    for q in range(1,61):
        T=lcm(L,q);d=gcd(L,q)
        allby={u:Counter() for u in units(L)}
        for u in units(T):allby[u%L][u%q]+=1
        for u,h in allby.items():
            expect={w for w in units(q) if (w-u)%d==0}
            assert set(h)==expect and len(set(h.values()))==1
            assert len(expect)==phi(q)//phi(d)
            counts['crt_fibers']+=1

examples=[]
for m0,core in ((3,CORE),(1,CORE+EXTRA)):
    L=lcm(6,*(len(fib[p])//gcd(len(fib[p]),m0) for p in core))
    assert L==(120 if m0==3 else 360)
    parts=[]
    for m in (m0,2*m0):
        data=[];s=F(0)
        for p,P in TAIL.items():
            q=P//gcd(P,m);d=gcd(q,L);N=phi(q)//phi(d)
            assert all(c(p,m,q,d,u)==1 for u in units(d))
            s+=F(1,N);data.append([p,P,q,d,N])
        assert s==(F(11,24) if m==m0 else F(11,12))
        T=lcm(6,*(len(fib[p])//gcd(len(fib[p]),m) for p in core+tuple(TAIL)))
        groups=[]
        for ell in (2,3,5):
            assert T%ell==0 and T//ell%6==0
            G=[p for p in core+tuple(TAIL) if (T//ell)%(len(fib[p])//gcd(len(fib[p]),m))]
            n=ell if T//ell%ell==0 else ell-1
            assert len(G)>=n
            groups.append([ell,n,G])
        assert T%6==0 and all(x in (2,3,5) for x in divs(T) if prime(x))
        parts.append(dict(m=m,tail_sum=str(s),data=data,period=T,groups=groups))
    examples.append(dict(m0=m0,core=list(core),L=L,total=len(core)+len(TAIL),parts=parts))
print(json.dumps(dict(primes=len(fib),counts=counts,examples=examples,root_proved=False),indent=2))
