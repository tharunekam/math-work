"""Compare exact blowup counts and random integer rounding to direct ordered triple sums."""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from math import comb,factorial
from random import Random
import json
rng=Random(712124)
def template(k):
    arcs=set()
    for i,j in combinations(range(k),2):
        v=rng.randrange(3)
        if v:arcs.add((i,j) if v==1 else (j,i))
    edges=set();triples=list(combinations(range(k),3));rng.shuffle(triples)
    for t in triples:
        if any(all((a,b) in arcs for b in t if b!=a) for a in t):continue
        if any(l not in t and all(tuple(sorted((a,b,l))) in edges for a,b in combinations(t,2)) for l in range(k)):continue
        if rng.randrange(5):edges.add(t)
    def ord(t):
        if len(set(t))==3:return tuple(sorted(t)) in edges
        if len(set(t))==1:return False
        x=next(a for a in t if t.count(a)==2);y=next(a for a in t if a!=x)
        return (x,y) in arcs
    h={}
    for t in product(range(k),repeat=3):
        forks=sum(all((t[a],t[b]) in arcs for b in range(3) if a!=b) for a in range(3))
        assert forks<=1 and not (forks and ord(t))
        h[t]=2*int(ord(t))+forks-1
    for q in combinations_with_replacement(range(k),4):assert not all(ord(t) for t in combinations(q,3))
    return arcs,edges,h
def val(h,p):return sum(p[i]*p[j]*p[k]*x for (i,j,k),x in h.items())
runs=triples=moments=compositions=0
for k in range(1,8):
 for trial in range(12):
    d,e,h=template(k);M=12+trial;draw=[rng.randrange(k) for _ in range(M)];a=[draw.count(i) for i in range(k)]
    O=sum(a[i]*a[j]*a[l] for i,j,l in e);A=sum(a[i]**2*a[j] for i,j in d);L=sum(a[i]*a[j] for i,j in d)
    Q=sum(a[i]*sum(a[j] for j in range(k) if (i,j) in d)**2 for i in range(k));K=108*O+54*A+27*Q
    S=sum(h[t] for t in combinations(draw,3));assert 54*S==K-9*M**3+27*M**2-81*L-18*M
    p=[F(x,M) for x in a];assert F(5,9)-val(h,p)==F(14*M**3-K,9*M**3)
    assert 2*(14*M**3-K)>=3*M*M+9*M-20 and val(h,p)<=F(5,9)-F(1,6*M)
    runs+=1;triples+=comb(M,3)
    if k>5:continue
    raw=[1+rng.randrange(7) for _ in range(k)];p=[F(x,sum(raw)) for x in raw]
    M=72*k;floor=[int(M*x) for x in p];r=M-sum(floor)
    if not r:continue
    v=[(M*x-z)/r for x,z in zip(p,floor)];expected=F()
    for ids in combinations_with_replacement(range(k),r):
        freq=[ids.count(i) for i in range(k)];ways=factorial(r);pr=F(1)
        for i,t in enumerate(freq):ways//=factorial(t);pr*=v[i]**t
        if pr:
            q=[F(x+y,M) for x,y in zip(floor,freq)];expected+=ways*pr*val(h,q);compositions+=1
    quad=cubic=F()
    for j,z in enumerate(v):
        y=[F(i==j)-v[i] for i in range(k)]
        quad+=z*sum(w*(p[l]*y[m]*y[n]+y[l]*p[m]*y[n]+y[l]*y[m]*p[n]) for (l,m,n),w in h.items())
        cubic+=z*val(h,y)
    W=val(h,p)
    assert expected-W==r*quad/M**2+r*cubic/M**3
    assert abs(expected-W)<=F(2*r*(3*M-2),M**3)
    assert W<=F(5,9)-F(1,864*k);moments+=1
print(json.dumps({'integer_blowups':runs,'triples_replayed':triples,'exact_random_roundings':moments,'rounded_compositions':compositions,'seed':712124},indent=2))
