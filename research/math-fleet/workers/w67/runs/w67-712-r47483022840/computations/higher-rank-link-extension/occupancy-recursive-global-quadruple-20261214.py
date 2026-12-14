from itertools import combinations
from fractions import Fraction as F
from math import comb, factorial, prod
from collections import Counter
q,r,t=9,5,4
H={frozenset(map(int,s)) for s in '0123 0124 0134 0157 0168 0234 0256 0278 0358 0367 0458 0467 1258 1267 1356 1378 1456 1478 2357 2368 2457 2468 3456 3478 5678'.split()}
assert len(H)==25
subs=lambda k: list(map(frozenset,combinations(range(q),k)))
assert Counter(sum(s<=b for b in H) for s in subs(3))=={1:68,2:16}
b=Counter(sum(a<=p for a in H) for p in subs(5))
assert [b[j] for j in range(6)]==[12,107,4,2,1,0]
keys=[(1,1,1,1,1),(2,1,1,1),(2,2,1),(3,1,1),(3,2)]
rates=dict(zip(keys,[371,63000,194040,158760,17280000]))
key=lambda x:tuple(sorted(filter(None,x),reverse=True))
def integ(w,es):
    p={0:1}
    for e in es:
        for v,c in list(p.items()): p[v+e]=p.get(v+e,0)-c
    return sum((F(c*w,w+v) for v,c in p.items()),F(0))
def factors(k):
    x=list(k);occ=[];absent=[]
    for i in range(len(x)+1):
        y=x.copy()
        if i==len(x):y.append(1)
        else:y[i]+=1
        cs=[key([v-(j==l) for l,v in enumerate(y)]) for j in range(len(y))]
        if (4,1) in cs:continue
        cs.remove(k);e=sum(rates[c] for c in cs)
        if i==len(x):absent=[e]*(q-len(x))
        else:occ.append(e)
    return occ,absent
def vals(k):
    o,a=factors(k)
    return [integ(rates[k],o+a[j:]) for j in range(len(a)+1)]
def density():
    f,g=map(vals,keys[:2])
    score=120*101*f[4]+240*sum(b[j]*g[j] for j in range(6))
    for k in keys[2:]:
        o,a=factors(k)
        mass=F(prod(range(q-len(k)+1,q+1))*120,prod(factorial(v) for v in Counter(k).values())*prod(factorial(v) for v in k))
        score+=mass*integ(rates[k],o+a)
    return score/(q**r-q)
def certify():
    f,g=map(vals,keys[:2]);A=(f[4]-f[0])/4
    B=g[1]-g[0];K=(g[5]-g[0]-5*B)/10
    star=101*f[4]+2*sum(b[j]*g[j] for j in range(6))
    worst=None;where=None;n=0
    for m in range(127):
        for U in range(max(0,84-4*m),85):
            D=4*m-84+U
            if U+D<12 or D>5*(84-U) or (U==0 and m<25) or (m,U)==(25,0):continue
            Q=min(2*D,5*(3*(U+D)-36)//6)
            if (m,U)==(26,0):Q=min(Q,19)
            loss=max(6*U*A,6*U*(f[4]-f[3])-comb(U,2)*(f[4]-2*f[3]+f[2]))
            upper=(126-m)*f[4]-loss+2*(126*g[0]+5*m*B+(D+Q)*K)
            gap=upper-star;n+=1
            assert gap<0,(m,U,gap)
            if worst is None or gap>worst:worst,where=gap,(m,U)
    assert n==4475 and where==(26,0)
    print('certificate',list(rates.values()),n,where,float(worst),density()*10**50//1)
assert density()*10**50//1==53957180245841628383050917488947136207875711167695
certify()
trials=accepted=0
for sweep in range(3):
    for k in keys:
        old=rates[k];best=density();br=old
        for ratio in [F(1,4),F(1,2),F(3,4),F(9,10),F(19,20),F(21,20),F(11,10),F(5,4),F(3,2),F(2),F(4)]:
            nr=max(1,int(old*ratio));rates[k]=nr;d=density();trials+=1
            if d>best:best,br=d,nr
        rates[k]=br;accepted+=br!=old
assert (trials,accepted)==(165,9)
assert list(rates.values())==[5,66150,203742,166698,1105920000]
assert density()*10**50//1==53998144036803921451648960890538485325703798018465
certify()
print('rate trials',trials,'accepted',accepted)
