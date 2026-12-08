"""Independent exact edge/circle census for the seven-slope mixed 24-cell grid.

No imported W50 enumerator. Directly solve each pair of cells for both
amplitudes, then enumerate all maximal compatible cliques of the endpoint
universe by the Bron–Kerbosch recurrence. Only after generating each clique
do we peel its distance graph and test for a positive-excess core.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import json

SLOPES = frozenset(map(F, ["37/20","2","61/28","34/15","5/2","7/2","4"]))
CELL = list(product(range(4),range(6)))
O = ((0,0), F(1))

def generator(ij):
    a,b,c,d = F(1),F(0),F(0),F(0)
    for _ in range(ij[0]):
        a,b,c,d = a-c,b-d,c+a,d+b
    for _ in range(ij[1]):
        a,b,c,d = (3*a-3*d)/2,(3*b-c)/2,(3*c+3*b)/2,(3*d+a)/2
    return a,b,c,d

def dot(x,y):
    a,b,c,d=x; e,f,g,h=y
    return a*e+3*b*f+c*g+3*d*h, a*f+b*e+c*h+d*g

GEN={i:generator(i) for i in CELL}
NORM={i:dot(GEN[i],GEN[i])[0] for i in CELL}
DOT={(i,j):dot(GEN[i],GEN[j]) for i in CELL for j in CELL}
assert all(dot(GEN[i],GEN[i])==(2**i[0]*3**i[1],0) for i in CELL)

def root(q):
    if q<0: return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

def roots(a,b,c):
    s=root(b*b-4*a*c)
    return set() if s is None else {(-b+s)/(2*a),(-b-s)/(2*a)}

@lru_cache(None)
def sq(p,q):
    (i,t),(j,s)=p,q
    a,b=DOT[i,j]
    return NORM[i]*t*t+NORM[j]*s*s-2*t*s*a,-2*t*s*b

def candidates():
    occurrences=defaultdict(set)
    for j in CELL:
        a,b=DOT[O[0],j]
        if b==0:continue
        for f,sign in product(SLOPES,(-1,1)):
            for s in roots(NORM[j],-2*(a+f*sign*abs(b)),F(1)):
                if s*sign>0:
                    val=sq(O,(j,s));assert val[0]/abs(val[1])==f
                    occurrences[val].add((j,s))
    assert all(len(v)==len(occurrences[(d[0],-d[1])]) for d,v in list(occurrences.items()))
    return occurrences

@lru_cache(None)
def edge_universe(d):
    edges=set()
    for i,j in combinations(CELL,2):
        a,b=DOT[i,j]
        if b==0:continue
        ts=-d[1]/(2*b)
        total=d[0]+2*a*ts
        for t2 in roots(NORM[i],-total,NORM[j]*ts**2):
            t=root(t2)
            if not t:continue
            for u in (t,-t):
                p=(i,u);q=(j,ts/u)
                assert sq(p,q)==d
                edges.add(frozenset((p,q)))
    return frozenset(edges)

def sign(a,b):
    if a==0:return (b>0)-(b<0)
    if b==0 or (a>0)==(b>0):return (a>0)-(a<0)
    dominates_a=a*a>3*b*b
    return ((a>0)-(a<0)) if dominates_a else ((b>0)-(b<0))

def both_le(left,right):
    a,b=right[0]-left[0],right[1]-left[1]
    return sign(a,b)>=0 and sign(a,-b)>=0

def maximal(comp):
    def rec(clique,P,X):
        if not P and not X:
            yield clique
            return
        pivot=max(P|X,key=lambda x:len(P&comp[x]))
        for v in sorted(P-comp[pivot]):
            yield from rec(clique|{v},P&comp[v],X&comp[v])
            P.remove(v);X.add(v)
    yield from rec(frozenset(),set(comp),set())

def audit(d,slopes,anchor):
    edges=edge_universe(d)
    points=frozenset.union(*edges); adj={p:set() for p in points}
    for e in edges:
        x,y=e; adj[x].add(y);adj[y].add(x)
    assert adj[O]==anchor
    distances={(p,q):sq(p,q) for p,q in combinations(sorted(points),2)}
    def ok(value):return value[1]==0 or value[0]/abs(value[1]) in slopes
    diameters=sorted({val for val in distances.values() if not ok(val)})
    best=0; total_cliques=0; positive=0;witness=None
    for diameter in [None]+diameters:
        comp={p:set() for p in points}
        for (p,q),z in distances.items():
            if diameter is None:
                present=ok(z)
            else:
                present=(ok(z) or z==diameter) and both_le(z,diameter)
            if present:comp[p].add(q);comp[q].add(p)
        # Every eligible set is contained in a maximal clique containing O.
        comp={p:comp[p]&comp[O] for p in comp[O]}
        for others in maximal(comp):
            clique=others|{O};total_cliques+=1
            core=set(clique)
            while True:
                erase={v for v in core if len(adj[v]&core)<2}
                if not erase:break
                core-=erase
            if O not in core or len(adj[O]&core)<3:continue
            core_edges=sum(len(adj[v]&core) for v in core)//2
            if core_edges<=len(core):continue
            positive+=1
            count=sum(len(adj[v]&clique) for v in clique)//2
            if count>best:
                best=count
                witness=[[*i,str(t)] for i,t in sorted(clique)]
    return dict(distance=list(map(str,d)),sites=len(points),edges=len(edges),modes=1+len(diameters),
                maximal_cliques=total_cliques,cliques_positive_core=positive,
                max_possible_edges_with_positive_core=best,witness=witness)

if __name__=="__main__":
    c=candidates(); active=SLOPES;res=[]
    centers={d:sites for d,sites in c.items() if d[1]>0 and len(sites)>=3}
    while True:
        cases=[audit(d,active,sites) for d,sites in sorted(centers.items()) if d[0]/d[1] in active]
        new={F(r["distance"][0])/F(r["distance"][1]) for r in cases if r["cliques_positive_core"]}
        res.append(dict(active=sorted(map(str,active)),survives=sorted(map(str,new)),cases=cases))
        if new==active:break
        active=frozenset(new)
    assert [set(s['survives']) for s in res]==[{"2","4"},{"2"},{"2"}]
    assert [r["max_possible_edges_with_positive_core"] for r in res[-1]["cases"]]==[8,8]
    print(json.dumps(res,indent=2))
