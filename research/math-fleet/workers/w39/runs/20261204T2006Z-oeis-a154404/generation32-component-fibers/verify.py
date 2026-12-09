"""Exact component-budget certificate; direct recurrence/trial division."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, isqrt
import json
CORE=(3,5,11,17,19,31,41,61,107,181)
EXTRA=(541,2521,109441)
TAIL1={383:768,5662847:768,6803327:768,19073614849:768,3023:864,19009:864,447901921:864,48265838239823:864}
TAIL2={251:250,751:750,2251:750,9001:1500,169501:1500,401:200,570601:200,601:600}
TAIL=TAIL1|TAIL2

def prime(p):
    return p>=2 and (p==2 or p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2)))

def period(p):
    a,b=0,1; out=[]
    while True:
        out.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):return out

def units(n):return [x for x in range(n) if gcd(x,n)==1]

def factors(n):
    f=[];d=2
    while d*d<=n:
        if n%d==0:
            f.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:f.append(n)
    return f

V={}
for p in CORE+EXTRA+tuple(TAIL):
    assert prime(p);V[p]=period(p)
for p,P in TAIL.items():assert len(V[p])==P

def cap(p,m,q,d,u):
    if p==5:return 2 if m%2 else 1
    if m%2:return 2 if 2%d==0 else 1
    return 2 if q%4==0 and (2*u-q//2)%d==0 else 1

def components(supports):
    todo=set(supports);out=[]
    while todo:
        group={min(todo)};free=set(supports[min(todo)]);todo-=group
        while True:
            add={p for p in todo if free & supports[p]}
            if not add:break
            for p in add:free|=supports[p]
            todo-=add;group|=add
        out.append((sorted(group),sorted(free)))
    return sorted(out)

examples=[];fiber_count=sample_count=0
for m0,core in ((3,CORE),(1,CORE+EXTRA)):
    L=lcm(6,*(len(V[p])//gcd(len(V[p]),m0) for p in core))
    assert L==(120 if m0==3 else 360)
    parts=[]
    for m in (m0,2*m0):
        qs={p:len(V[p])//gcd(len(V[p]),m) for p in core+tuple(TAIL)}
        supports={p:set(factors(qs[p]//gcd(qs[p],L))) for p in TAIL}
        comps=components(supports)
        assert {frozenset(g) for g,_ in comps}=={frozenset(TAIL1),frozenset(TAIL2)}
        costs={};data=[]
        for p in TAIL:
            q=qs[p];d=gcd(q,L);N=len(units(q))//len(units(d))
            hist={u:Counter() for u in units(d)}
            for u in units(q):hist[u%d][V[p][m*u%len(V[p])]]+=1
            for u,h in hist.items():
                assert sum(h.values())==N and h[0]==0
                assert max(h.values())<=cap(p,m,q,d,u)==1
                fiber_count+=1;sample_count+=N
            costs[p]=Fraction(1,N);data.append([p,len(V[p]),q,d,N,sorted(supports[p])])
        budgets=[]
        for group,free in comps:
            budget=sum((costs[p] for p in group),Fraction())
            assert budget<1
            budgets.append(dict(primes=group,free=free,budget=str(budget)))
        total=sum(costs.values(),Fraction())
        assert total==(Fraction(151,120) if m==m0 else Fraction(103,60))
        T=lcm(6,*qs.values());peels=[]
        for ell in factors(T):
            assert (T//ell)%6==0
            G=[p for p,q in qs.items() if (T//ell)%q]
            n=ell if (T//ell)%ell==0 else ell-1
            assert len(G)>=n
            peels.append([ell,n,G])
        parts.append(dict(m=m,period=T,groups=budgets,total=str(total),peeling=peels,data=data))
    examples.append(dict(parity='odd' if m0==3 else 'even',m0=m0,L=L,core=list(core),total_primes=len(core)+len(TAIL),parts=parts))
print(json.dumps(dict(fibers=fiber_count,samples=sample_count,examples=examples,root_proved=False),indent=2))
