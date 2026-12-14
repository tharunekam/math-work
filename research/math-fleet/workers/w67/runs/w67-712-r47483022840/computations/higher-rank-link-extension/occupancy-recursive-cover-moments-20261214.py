from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import factorial, prod, comb
q,r,t=9,5,4
V=set(range(q))
H={frozenset(map(int,s)) for s in '0123 0124 0134 0157 0168 0234 0256 0278 0358 0367 0458 0467 1258 1267 1356 1378 1456 1478 2357 2368 2457 2468 3456 3478 5678'.split()}
assert len(H)==25
subs=lambda k: list(map(frozenset, combinations(V,k)))
d={s:sum(s<=b for b in H) for s in subs(3)}
assert Counter(d.values())=={1:68,2:16}
b=Counter(sum(a<=p for a in H) for p in subs(5))
assert [b[j] for j in range(6)]==[12,107,4,2,1,0]
assert [sum(b[j]*comb(j,h) for j in range(6)) for h in range(1,6)]==[125,16,6,1,0]
rates={(1,1,1,1,1):371,(2,1,1,1):63000,(2,2,1):194040,(3,1,1):158760,(3,2):17280000}
key=lambda x:tuple(sorted(filter(None,x),reverse=True))
def integ(w,es):
    p={0:1}
    for e in es:
        for v,c in list(p.items()): p[v+e]=p.get(v+e,0)-c
    return sum((F(c*w,w+v) for v,c in p.items()),F(0))
def density(hist):
    score=F(0)
    for k,w in rates.items():
        x=list(k); occ=[]; absent=[]
        for i in range(len(x)+1):
            y=x.copy()
            if i==len(x):y.append(1)
            else:y[i]+=1
            cs=[key([v-(j==l) for l,v in enumerate(y)]) for j in range(len(y))]
            if (4,1) in cs:continue
            cs.remove(k);e=sum(rates[c] for c in cs)
            if i==len(x):absent=[e]*(q-len(x))
            else:occ.append(e)
        if len(x)==5:score+=120*(126-25)*integ(w,occ+absent[t:])
        elif len(x)==4:score+=240*sum(hist[j]*integ(w,occ+absent[j:]) for j in range(6))
        else:
            mass=F(prod(range(q-len(x)+1,q+1))*120,prod(factorial(v) for v in Counter(x).values())*prod(factorial(v) for v in x))
            score+=mass*integ(w,occ+absent)
    return score/(q**r-q)
old=density([14,101,10,0,1,0]);new=density([b[j] for j in range(6)])
assert old*10**50//1==53954293959189929355086079371651157781464077021567
assert new*10**50//1==53957180245841628383050917488947136207875711167695
assert new>old
print('old',old*10**50//1,'new',new*10**50//1, 'float',float(new),'gain',float(new-old))
print('hist',b)
