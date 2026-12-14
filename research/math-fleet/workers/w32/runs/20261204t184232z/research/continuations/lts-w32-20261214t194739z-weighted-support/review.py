from itertools import combinations
from math import isqrt, gcd, prod
from collections import defaultdict, Counter
import json


def norm_reps(n):
    out = set()
    lim = isqrt(4*n//3)
    for y in range(-lim, lim+1):
        z = 4*n-3*y*y
        k = isqrt(z)
        if k*k == z:
            for v in {-k,k}:
                if (v+y)%2 == 0:
                    out.add(((v+y)//2,y))
    return sorted(out)


def norm(x,y):
    return x*x-x*y+y*y


def valuation(n,p):
    e=0
    while n%p==0:
        e+=1;n//=p
    return e


def rep_formula(n):
    if n<1:return 0
    count=6;p=2
    while p*p<=n:
        e=0
        while n%p==0:e+=1;n//=p
        if p%3==1:count*=e+1
        elif p%3==2 and e%2:return 0
        p+=1
    if n>1:
        if n%3==2:return 0
        if n%3==1:count*=2
    return count


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def review():
    P=[7,13,19,31];roots=[next(r for r in range(p) if (r*r+r+1)%p==0) for p in P]
    reps=0;orient_tests=0;strict=0
    for L in range(1,3001):
        Z=norm_reps(L);assert len(Z)==rep_formula(L);reps+=len(Z)
        histogram=Counter(sum(1<<i for i,(p,r) in enumerate(zip(P,roots)) if (x+r*y)%p==0) for x,y in Z)
        for T in range(1<<len(P)):
            J=T
            while True:
                actual=sum(v for t,v in histogram.items() if t&T==J)
                d=prod(p for i,p in enumerate(P) if J>>i&1)
                before=rep_formula(L//d) if L%d==0 else 0
                denom=prod(valuation(L,p)+1 for i,p in enumerate(P) if T>>i&1 and not J>>i&1)
                assert before%denom==0 and actual==before//denom
                orient_tests+=1;strict+=before>actual
                if J==0:break
                J=(J-1)&T
    trip=sharp=groups=0;strict_cap=0
    for p in [7,13,19,31,37]:
        r=next(r for r in range(p) if (r*r+r+1)%p==0)
        for e in range(1,4):
            for q in [7,13,19,31]:
                if q==p:continue
                for s in [7,13,19,31]:
                    if s==p:continue
                    L=p**e*q*s
                    if L>2_000_000:continue
                    C=defaultdict(list)
                    for x,y in norm_reps(L):
                        u=(x+r*y)%p
                        if u:C[u].append((x,y))
                    for Z in C.values():
                        if len(Z)<2:continue
                        groups+=1;D=p**(e+3)
                        if D>3*L:assert len(Z)<=2
                        if len(Z)>=3:assert len(Z)**3*D<=287*L
                        strict_cap+=D>3*L>=p**3
                        for a,b,c in combinations(Z,3):
                            v=det(a,b,c);assert v and v%D==0
                            trip+=1;sharp+=v%(D*p)!=0
    A=[(0,0),(1,0),(0,2),(3,0)];B=[(-66,-127),(-94,27),(123,34),(109,111)]
    assert all((x+2*y)%7!=2 for x,y in A)
    assert all((x+2*y)%7==2 for x,y in B)
    assert all(norm(*b)==12103 for b in B)
    labels=sorted({norm(a[0]-b[0],a[1]-b[1]) for a in A for b in B})
    vals=[det(*t) for t in combinations(B,3)]
    assert len(labels)==13 and gcd(*labels)==1 and all(v%7**5==0 and v%7**6!=0 for v in vals)
    return dict(norm_labels=3000,representations=reps,orientation_capacity_checks=orient_tests,strict_orientation_count_reductions=strict,nontrivial_groups=groups,triangle_valuation_checks=trip,sharp_valuations=sharp,strict_two_point_exclusions=strict_cap,witness=dict(A=A,B=B,labels=labels,determinants=vals,edges=len(A)*len(B),gcd=gcd(*labels)))

if __name__=='__main__':
    print(json.dumps(review(),indent=2))
