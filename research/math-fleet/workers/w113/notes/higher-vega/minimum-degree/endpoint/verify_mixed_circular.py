"""Exact physical selectors for phase-balanced columns with arbitrary missing sites."""
from fractions import Fraction as F
from itertools import product
import json
import random

def edge(k,x,y):
    d=(y-x)%(6*k)
    return k<=d<2*k or 4*k<d<=5*k

def cost(k,w):
    return sum(w[i]*w[j] for i in range(6*k) for j in range(i) if edge(k,i,j))

def halves(w):
    k=len(w)//6
    p=[sum(w[r::k]) for r in range(k)]
    h=max(range(k),key=p.__getitem__)
    if h:
        rot=w[h:]+w[:h]
        child=halves(rot)
        return child[-h:]+child[:-h]
    candidates=[]
    for seam in {0,1%k}:
        phases=[((j-seam)%(6*k)//k)%3 for j in range(6*k)]
        for i in range(3):
            for q in [(i+1)%3,(i+2)%3]:
                x=[t if a==i else F(0) for t,a in zip(w,phases)]
                remaining=F(1,2)-sum(x)
                assert remaining==F(1,6)
                dest=[j for j,a in enumerate(phases) if a==q]
                dest.sort(key=lambda j:sum(x[v] for v in range(6*k) if edge(k,j,v)))
                for j in dest:
                    x[j]=min(w[j],remaining)
                    remaining-=x[j]
                assert remaining==0
                candidates.append(x)
    if all(w[a*k] for a in range(6)):
        x=[F(0)]*(6*k)
        for a in (0,2,4):
            x[a*k]=w[a*k]
        if k>1:
            light=[w[a*k+r]/(1-p[0]) for a in range(6) for r in range(1,k)]
            y=halves(light)
            for a in range(6):
                for r in range(1,k):
                    x[a*k+r]=(1-p[0])*y[a*(k-1)+r-1]
        candidates.append(x)
    return min(candidates,key=lambda x:cost(k,x))

def full():
    return [F(1,6)]*6

def path(r,rotation):
    a=[r/3,F(1,3),F(1,3),(1-r)/3,F(0),F(0)]
    return a[rotation:]+a[:rotation]

def test(cols):
    z=sum(p for p,v in cols)
    k=len(cols)
    w=[p*v[a]/z for a in range(6) for p,v in cols]
    assert all(sum(w[j] for j in range(6*k) if edge(k,i,j))>=F(1,3) for i in range(6*k) if w[i])
    x=halves(w)
    assert sum(x)==F(1,2) and all(0<=a<=b for a,b in zip(x,w))
    v=cost(k,x)
    s=5-72*v
    assert s>=0 and s*s>=13
    return v

if __name__=='__main__':
    rng=random.Random(113603)
    profiles=[full()]+[path(F(j,4),d) for j in range(5) for d in range(6)]
    count=0
    worst=F(0)
    for p in profiles:
        worst=max(worst,test([(1,p)]))
        count+=1
    for k in range(2,8):
        for j in range(28):
            cols=[(rng.randrange(1,13),rng.choice(profiles)) for r in range(k)]
            if j%3==0:
                cols[0]=(30,full())
            if j%5==0:
                cols[1]=(36,path(F(1,3),j%6))
            worst=max(worst,test(cols))
            count+=1
    print(json.dumps(dict(physical_weightings=count,maximum_observed=str(worst),
          cap='(5-sqrt(13))/72',one_column_profiles=len(profiles)),sort_keys=True))
