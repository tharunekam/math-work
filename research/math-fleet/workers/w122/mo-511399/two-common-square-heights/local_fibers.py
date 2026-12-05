"""Eliminate squarefree classes only when the two simultaneous norm equations fail locally."""
from functools import lru_cache
from math import isqrt,prod
from w10_follow import factors,records,root_count,squarefree_choices

@lru_cache(maxsize=8192)
def multiples(d,m):return frozenset(d*x*x%m for x in range(m))

def compatible(a,b,c,classes):
    for modulus in [64,27,25,49,121,169]:
        xs=range(modulus);first=[(1+c*x)%modulus for x in xs];second=[(1+a*x)*(1+b*x)%modulus for x in xs]
        approved=set()
        for remainder in {d%modulus for d in classes}:
            squares=multiples(remainder,modulus)
            if any(u in squares and v in squares for u,v in zip(first,second)):approved.add(remainder)
        classes=[d for d in classes if d%modulus in approved]
    for p in factors(abs(a-b)):
        if p<5 or a%p==0:continue
        u=(1-c*pow(a,-1,p))%p
        if u and pow(u,(p-1)//2,p)==1:
            classes=[d for d in classes if d%p==0 or pow(d,(p-1)//2,p)==1]
    return classes

def plan(abc):
    candidates=[]
    for i,c in enumerate(abc):
        a,b=[n for n in abc if n!=c];k=b-a;kfac=factors(k);support=factors(abs((a-c)*(b-c)));cp=factors(c)
        ds=[d for d in squarefree_choices(support) if all((p==2 and d%2) or (p>2 and pow(d,(p-1)//2,p)==1) for p in cp)]
        ds=compatible(a,b,c,ds)
        cost=sum(prod(1+sum(root_count(a*b*d,p,2*j) for j in range(1,e+1)) for p,e in kfac.items()) for d in ds)
        candidates.append((cost,a,b,c,kfac,ds))
    return min(candidates,key=lambda r:r[0])

def search(abc,bound,budget):
    n,a,b,c,kfac,classes=plan(abc);row={'abc':abc,'base':[a,b,c],'estimatedStreams':n,'classes':len(classes)}
    if n>budget:return {**row,'status':'budget_skipped'}
    found={};norms=0
    for d in classes:
        for U,V in records(a*b*d,b-a,kfac,2*a*b*bound+a+b):
            norms+=1;x,rem=divmod(U-a-b,2*a*b)
            if rem or not 1<=x<=bound:continue
            w,rem=divmod(1+c*x,d)
            if rem or isqrt(w)**2!=w:continue
            value=prod(1+z*x for z in abc);y=isqrt(value);assert y*y==value;found[x]=y
    return {**row,'status':'completed','bound':str(bound),'norms':norms,'marks':sorted(found.items())}
