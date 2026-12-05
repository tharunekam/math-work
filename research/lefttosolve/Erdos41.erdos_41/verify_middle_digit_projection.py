from itertools import combinations_with_replacement
from collections import Counter
import random
rng=random.Random(4820261205)
def b3(s):
    t=[sum(x) for x in combinations_with_replacement(s,3)]
    return len(t)==len(set(t))
checks=0; cases=0; active=0
for b,d in [(2,4),(2,5),(2,6),(3,3),(3,4),(5,3)]:
    M=b**d
    sets=[()] + [(i,) for i in range(M)]
    for _ in range(450):
        s=[]; xs=list(range(M)); rng.shuffle(xs)
        for x in xs:
            if b3(s+[x]):s.append(x)
        sets.append(tuple(sorted(s)))
    for S in sets:
        for l in range(d):
            for k in range(1,d-l+1):
                q,r=b**l,b**k
                f=lambda x:(x//q)%r
                R={f(x) for x in S if rng.randrange(3)}
                P=[x for x in S if f(x) in R]
                cnt=Counter(map(f,P)); m=len(P); n=len(cnt)
                if not n:continue
                T=sum(z*(z-1) for z in cnt.values()); u=max(cnt.values())
                s=max(cnt,key=cnt.get); V=set(); labels=0
                for a in P:
                    if f(a)!=s:continue
                    for x in P:
                        for y in P:
                            if x==y or y==a or f(x)!=f(y):continue
                            if f(x)==s and a>x:continue
                            z=a+x-y
                            assert f(z) in {(s-1)%r,s,(s+1)%r}
                            assert -M<=z<2*M and z not in V and z not in P
                            V.add(z); labels+=1;checks+=1
                assert 2*labels==2*u*T-u*u*(u-1)
                assert labels+u<=9*M//r
                assert (m-n)**3*r<=18*M*n*n
                cases+=1;active+=m>n
print(cases,active,checks)
