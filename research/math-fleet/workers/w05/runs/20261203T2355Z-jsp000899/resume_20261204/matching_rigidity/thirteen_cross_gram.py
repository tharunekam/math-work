"""Necessary rank disjunctions on mixed four-site Gram determinants."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product,permutations
from thirteen_multi_geometry import chord
def setup(ranks,raw):
    groups=defaultdict(list)
    for t,v in raw.items():groups[tuple(sorted(v.items()))].append(t)
    reps={}
    for poly,ts in sorted(groups.items(),key=lambda row:(len(row[0]),row[0])):
        l=max(ranks[t][0] for t in ts);h=min(ranks[t][1] for t in ts)
        if l==h and l not in reps:reps[l]=poly
    return reps

def options(ranks,raw):
    reps=setup(ranks,raw)
    choices={}
    for t,(l,h) in ranks.items():
        if t in raw:choices[t]=(tuple(sorted(raw[t].items())),)
        elif all(i in reps for i in range(l,h+1)):choices[t]=tuple(reps[i] for i in range(l,h+1))
    quart=[]
    for sites in combinations(range(13),4):
        ts=tuple(chord(i,j) for i,j in combinations(sites,2))
        if all(t in raw for t in ts) or not all(t in choices for t in ts):continue
        opts=[choices[t] for t in ts]
        n=1
        for a in opts:n*=len(a)
        size=sum(max(len(f) for f in a) for a in opts)
        quart.append((n,size,sites,opts))
    return sorted(quart,key=lambda z:z[:3])
def lsum(a,b,sign=1):
    r=a.copy()
    for m,v in b.items():r[m]+=sign*v
    return r
def lmul(a,b):
    c=Counter()
    for i,v in a.items():
        if v:
            for j,w in b.items():
                if w:c[tuple(a+b for a,b in zip(i,j))]+=v*w
    return c
@lru_cache(None)
def laurent(p):
    c=Counter()
    for m,v in p:
        if not any(m):c[m]+=v
        else:
            assert v%2==0
            c[m]+=v//2;c[tuple(-j for j in m)]+=v//2
    return c
@lru_cache(None)
def determinant(p):
    # Edge order 01,02,03,12,13,23. Use twice the usual Gram matrix.
    A,B,C,D,E,F=map(laurent,p)
    X=lsum(lsum(A,B),D,-1);Y=lsum(lsum(A,C),E,-1);Z=lsum(lsum(B,C),F,-1)
    out=Counter()
    for a,b,c,scale in [(A,B,C,8),(X,Y,Z,2),(A,Z,Z,-2),(B,Y,Y,-2),(C,X,X,-2)]:
        for t,v in lmul(a,lmul(b,c)).items():out[t]+=scale*v
    vals=tuple(sorted((t,v if not any(t) else 2*v) for t,v in out.items() if v and (not any(t) or next(i for i in t if i)>0)))
    return vals
def conditions(r,raw,max_choices=1):
    out=set()
    for n,size,sites,opts in options(r,raw):
        if n>max_choices:break
        row=tuple(sorted({determinant(v) for v in product(*opts)}))
        if () not in row:out.add(row)
    return sorted(out,key=lambda s:(len(s),sum(map(len,s)),s))
