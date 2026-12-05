"""Independent arithmetic replay of every individual W842 fallback coloring."""
from pathlib import Path
from hashlib import sha256
from math import factorial, gcd
import json

D=Path(__file__).resolve().parent
load=lambda p:json.loads((D/p).read_text())
intervals=load('triangle-intervals.json');missing=load('triangle-remaining.json')
marked=load('marked-cases.json');homogeneous=load('homogeneous-cases.json')
counts={'pairs':0,'triangle':0,'marked':0,'homogeneous':0}; seen=set()
# Derive gaps independently by generating all positive even multiples of each
# primorial prefix, testing the next prime explicitly and including all edges.
cut={3:108,5:700,7:2548,11:9196,13:16900,17:35836,19:218044,23:2223916}; primes=tuple(cut)
expected=set()
for p,cap in cut.items():
    stride=2
    for q in primes:
        if q>=p:break
        stride*=q
    expected.update((g,p) for g in range(stride,cap,stride) if g%p and max(2*g+3,11)<=min((g+1)**2,p*(g+1)))
assert {(r[0],r[1]) for r in intervals}==expected and len(intervals)==len(expected)
for g,p,lo,hi,bound,ranges,exceptions in intervals:
    assert lo==max(11,2*g+3) and hi==min((g+1)**2,p*(g+1))
    nondiv=next(n for n in range(2,p+1) if g%n)
    assert bound==min(hi,nondiv*(g+1));counts['pairs']+=bound-lo+1
    valid=bytearray(bound-lo+1)
    for l,r,q,b in ranges:
        L=max(t for t in range(max(0,b//3-2),b//3+1) if t%2==1);e=b-3*L
        assert l<=r and lo<=l and r<=bound and q>=2 and e>=0
        assert all((q*b-g)%j!=0 for j in range(2,q+1))
        for c in range(l,r+1):
            m=c-g;d=c-q*(3*L+e)-1
            assert 0<=d<=L and 3*L+e+d+1<m and q*(L+e)+d+1<m
            assert m-1-d==q*b-g and valid[c-lo]==0
            valid[c-lo]=1;counts['triangle']+=1
    ex=[i+lo for i,val in enumerate(valid) if not val];assert ex==exceptions
    seen.update((c,c-g) for c in ex)
assert seen==set(map(tuple,missing));assert len(seen)==len(missing)
for c,m,a,b,r,s,qa,qb in marked:
    assert (c,m) in seen and 0<a<=b and r<=a and s<=b and c==a*b+r+s+1
    assert qa in (0,1) and qb in (0,1) and (not qa or r==1) and (not qb or s==1)
    for i in range(a+1):
        ulo,uhi=(int(i>0),)*2 if qa else (max(0,i+r-a), min(r,i))
        for j in range(b+1):
            vlo,vhi=(int(j>0),)*2 if qb else (max(0,j+s-b),min(s,j))
            assert not ulo+vlo<=m-1-i*j<=uhi+vhi
    seen.remove((c,m));counts['marked']+=1
for c,m,a,b,*modes in homogeneous:
    assert (c,m) in seen and a+b<=2*c and all(0<=k<=2 for k in modes)
    def price(i,j):
        sizes=[i*(i-1)//2,i,j*(j-1)//2,j,i*j]
        return 1+sum((0,min(1,n),n)[k] for n,k in zip(sizes,modes))
    assert price(a,b)==c and all(price(i,j)!=m for i in range(a+1) for j in range(b+1))
    seen.remove((c,m));counts['homogeneous']+=1
assert not seen and sum(counts[k] for k in ('triangle','marked','homogeneous'))==counts['pairs']
counts.update(gaps=len(intervals),maximum_eligible_c=max(r[4] for r in intervals),intervals=sum(len(r[5]) for r in intervals),uncovered=0)
fs=['triangle_intervals.py','triangle-intervals.json','triangle-remaining.json','marked_search.cpp','marked-cases.json','homogeneous_search.cpp','homogeneous-cases.json','check_fallback.py'];receipt={'scope':'Executable verification of the bounded fallback arithmetic; the registered target requires separate Lean composition.','counts':counts,'sha256':{f:sha256((D/f).read_bytes()).hexdigest() for f in fs}};(D/'fallback-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(counts)
