"""Prove consecutive signed comparisons from lower-level group fiber profiles."""
import json
import sys
from collections import Counter
from pathlib import Path

def images(x,m):
    a,b,c,d=x
    yield x
    for y in [(-c,-d,a,b),(c,d,-a,-b),(a+c,b+d,c,d),(a-c,b-d,c,d),
              (b,-a,d,-c),(-b,a,-d,c),(a,b+a,c,d+c),(a,b-a,c,d-c)]:
        yield tuple(i%m for i in y)

def profile(X,m):
    f=Counter(tuple(i%m for i in x) for x in X)
    lower={}
    for x,v in f.items():
        for y in images(x,m): lower[y]=max(v,lower.get(y,0))
    return [sum(lower.values())-len(X),m,len(f),max(f.values())]

def run(n,rank,D,j,X):
    if j<1 or not X:return None
    divisors=[m for m in range(2,n) if n%m==0]
    profiles=[profile(X,m) for m in divisors]
    if not profiles:return None
    if max(z[0] for z in profiles)>rank[j-1]:raise ValueError('invalid bound')
    first=next((z for z in profiles if z[0]>=rank[j]),None)
    best=max(profiles,key=lambda z:(z[0],-z[1]))
    folded=next((z for z in profiles if z[0]>=rank[j] and z[2]<len(X)),None)
    return dict(n=n,j=j,D=D,mass=len(X),sphere=rank[j],previous=rank[j-1],smallest=first,best=best,folded=folded)

def data(path):
    seen=set()
    for line in open(path):
        a=json.loads(line);n=a['n']
        if n in seen:continue
        seen.add(n)
        if 'selected' in a:
            rank=a['rank'];D=len(rank)-1; X=set()
            levels={}
            for j,*x in a['selected']:levels.setdefault(j,[]).append(tuple(x))
            for j in range(D,a['j']-1,-1):
                X.update(levels.get(j,[]));assert len(X)==sum(rank[j:])
                yield n,rank,D,j,X
        else:
            rank=a['signed'];D=len(rank)-1;X=set(map(tuple,a['terminal']))
            assert len(X)==rank[-1]
            yield n,rank,D,D,X

if __name__=='__main__':
    used=set()
    for path in sys.argv[1:]:
        for n,rank,D,j,X in data(path):
            if (n,j) in used:continue
            used.add((n,j))
            result=run(n,rank,D,j,X)
            if result:print(json.dumps(result,separators=(',',':')),flush=True)
