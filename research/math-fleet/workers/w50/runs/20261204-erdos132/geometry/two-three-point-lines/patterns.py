"""Classify the ten squared pin distances of two intersecting three-point lines."""
from functools import lru_cache
from itertools import product
EDGES=((0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(1,3),(2,3),(1,4),(2,4))
def actions():
    rows=[]
    for s,a,b in product(range(2),repeat=3):
        u,v=[1,2][::(-1 if a else 1)],[3,4][::(-1 if b else 1)]
        p=[0,*(v+u if s else u+v)]
        rows.append([EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES])
    return rows
def normalize(row):
    seen={};return tuple(seen.setdefault(x,len(seen)) for x in row)
def patterns():
    action=actions();seeds=[];skip=set()
    def visit(colors,k):
        if len(colors)==10:
            if colors in skip or k>8:return
            skip.update(normalize(colors[i] for i in a) for a in action)
            seeds.append(colors);return
        for n in range(min(8,k+1)):
            q=colors+(n,)
            if len(q) in (3,6) and len(set(q[-3:]))==1:continue
            visit(q,max(k,n+1))
    visit((),0);return seeds
def arithmetic_progression(data):
    x,y,z=data
    return -1 if x==y else 2 if x==z else .5 if y==z else None
if __name__=='__main__':
    import json,collections
    q=patterns();print(json.dumps({'orbits':len(q),'byClasses':dict(sorted(collections.Counter(max(v)+1 for v in q).items())),'byProgressions':dict(sorted(collections.Counter(sum(arithmetic_progression(y) is not None for y in (v[:3],v[3:6])) for v in q).items()))},indent=2))
