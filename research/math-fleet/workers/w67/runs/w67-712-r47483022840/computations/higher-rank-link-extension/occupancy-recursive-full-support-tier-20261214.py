from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from operator import xor

@lru_cache(None)
def beta(h,n):
    return prod((F(h*i,1+h*i) for i in range(1,n+1)),start=F(1))

def masses(r,q):
    d={(0,0):1}
    for _ in range(r):
        e=defaultdict(int)
        for (s,h),v in d.items():
            if q>s:e[s+1,h+1]+=(q-s)*v
            if h:e[s,h-1]+=h*v
            if s>h:e[s,h]+=(s-h)*v
        d=e
    assert sum(d.values())==q**r
    return d

def small_profile_sum(r,q,precover):
    out=F(0)
    for (s,h),v in masses(r,q).items():
        if not (2<=s<=r-2 and h and (s,h)!=(2,1)): continue
        n=q-s
        out+=v*beta(h,n)
        if h==1:
            if not precover:
                out-=F(v,s*comb(q,s))
            elif r==2*s-1:
                # Then every nonsingleton must have size exactly two.
                assert v==q*comb(q-1,s-1)*factorial(r)//2**(s-1)
                out-=F(v,s*comb(q,s))
    return out

def bound(r,q,m,hist,precover=True):
    t=q-r
    first=F(factorial(r)*(comb(q,t)-m))
    second=F(factorial(r)*(r-1),2)*sum(v*beta(r-2,t+1-j) for j,v in hist.items())
    den=q**r-q
    return (first+second+small_profile_sum(r,q,precover))/den,(first+second)/den

def steiner(r,q,precover=True):
    t=q-r
    m,rem=divmod(comb(q,t-1),t)
    assert rem==0
    h1=m*r; h0=comb(q,t+1)-h1
    assert h0>=0
    return bound(r,q,m,{0:h0,1:h1},precover)

@lru_cache(None)
def integral(rates):
    if 0 in rates: return F(0)
    coeff={0:1}
    for rate in rates:
        nxt=defaultdict(int)
        for k,v in coeff.items():nxt[k]+=v;nxt[k+rate]-=v
        coeff=nxt
    return sum((F(v,k+1) for k,v in coeff.items()),F(0))

def direct(r,q,H,precover):
    t=q-r
    H={frozenset(a) for a in H}
    assert all(any(Face<=B for B in H) for Face in map(frozenset,combinations(range(q),t-1)))
    hist=Counter(sum(B<=P for B in H) for P in map(frozenset,combinations(range(q),t+1)))
    def kind(a):
        s=sum(x>0 for x in a);h=a.count(1)
        return s,h
    def marked(a):
        s,h=kind(a)
        return (s,h)==(2,1) or (s==r and frozenset(i for i,x in enumerate(a) if x==0) in H) or (precover and s>=2 and h==0)
    count=0; parents=0; total=F(0)
    for word in combinations_with_replacement(range(q),r):
        a=tuple(word.count(i) for i in range(q));s,h=kind(a)
        if s<2 or marked(a):continue
        rates=[]
        for i in range(q):
            p=list(a);p[i]+=1
            cs=[]
            for j in range(q):
                if j==i or not p[j]:continue
                c=p.copy();c[j]-=1;cs.append(tuple(c))
            parents+=1
            if any(marked(c) for c in cs):continue
            if any(kind(c)[0]<s for c in cs):continue
            rates.append(sum(kind(c)[0]==s for c in cs))
        actual=integral(tuple(sorted(rates)))
        if s==r:expected=F(1)
        elif s==r-1:
            P=frozenset(i for i,x in enumerate(a) if not x)
            j=sum(B<=P for B in H)
            expected=beta(r-2,t+1-j)
        elif h==0:expected=F(0)
        elif h>=2:expected=beta(h,q-s)
        else:
            expected=beta(1,q-s)
            if not precover or r==2*s-1:expected-=F(1,s*comb(q,s))
        assert actual==expected,(r,q,a,precover,rates,actual,expected)
        total+=actual*F(factorial(r),prod(factorial(x) for x in a))
        count+=1
    exact,old=bound(r,q,len(H),hist,precover)
    assert total/(q**r-q)==exact
    return count,parents,exact,old

cases=[(4,6,[(i,i+1) for i in range(0,6,2)]),
       (4,7,[tuple(sorted((i,(i+1)%7,(i+3)%7))) for i in range(7)]),
       (4,8,[B for B in combinations(range(8),4) if reduce(xor,B)==0]),
       (5,7,[(0,i) for i in range(1,7)]),
       (6,8,[(i,i+1) for i in range(0,8,2)]),
       (6,9,[B for B in combinations(range(9),3) if all(sum(x//(3**j)%3 for x in B)%3==0 for j in range(2))]),
       (7,9,[(0,i) for i in range(1,9)])]
checks=parents=0
for r,q,H in cases:
    old=direct(r,q,H,False);new=direct(r,q,H,True)
    checks+=old[0]+new[0];parents+=old[1]+new[1]
    assert new[2]>=old[2]>=old[3]
    if r>=6: assert new[2]>old[2]>old[3]
    print(r,q,'tier',old[2],float(old[2]),'precovered',new[2],float(new[2]),'truncated',float(old[3]))
print('checked occupancies',checks,'parents',parents)
for q in [8,16,32,64]:
    r=q-4
    a,b=steiner(r,q);c,_=steiner(r,q,False)
    assert a>=c>=b
    if r>=6: assert a>c>b
    print('affine',r,q,'truncated',float(b),'tier',float(c),'precovered',float(a))
print('rank6 matching',steiner(6,8)[0])
