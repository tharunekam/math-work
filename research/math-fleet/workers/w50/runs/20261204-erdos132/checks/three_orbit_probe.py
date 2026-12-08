from itertools import combinations
from collections import Counter
from math import comb
import json

def add(a,b): return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
def neg(a): return (-a%3)%3 + 3*((- (a//3))%3)
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    x,y=a%3,a//3; u,v=b%3,b//3
    return (x*u-y*v)%3 + 3*((x*v+y*u)%3)

def clique_max(adj):
    best=0; calls=0
    def dfs(P,n):
        nonlocal best,calls
        calls+=1
        if n>best: best=n
        while P and n+P.bit_count()>best:
            bit=P&-P; i=bit.bit_length()-1; P^=bit
            dfs(P&adj[i],n+1)
    dfs((1<<len(adj))-1,0)
    return best,calls

pts=[(x,y) for x in range(9) for y in range(9)]
non_square=next(d for d in range(1,9) if d not in {mul(a,a) for a in range(1,9)})
def norms(x,y,kind):
    if kind=='split': return mul(x,y)
    if kind=='anisotropic': return sub(mul(x,x),mul(non_square,mul(y,y)))
    return mul(x,x)
all_hist={}; calls=0
for kind in ('split','anisotropic','rank_one'):
    by_label=[[0]*9 for _ in pts]
    for i,(x,y) in enumerate(pts):
        for j,(u,v) in enumerate(pts):
            if i!=j: by_label[i][norms(sub(x,u),sub(y,v),kind)]|=1<<j
    hist={}
    for k in (1,2,3):
        h=Counter()
        for pal in combinations(range(1,9),k):
            adj=[sum(row[d] for d in pal) for row in by_label]
            m,c=clique_max(adj); calls+=c; h[m]+=1
            assert m<= (3 if k==1 else 9)
        hist[k]=dict(sorted(h.items()))
    all_hist[kind]=hist

# Exhaust all bipartite graphs on four rows and four columns, compare
# independent matching and vertex-cover algorithms.
match_cover=0; profile=Counter()
for mask in range(1<<16):
    rows=[(mask>>(4*i))&15 for i in range(4)]
    states={0}
    for r in rows:
        states=states|{s|(1<<j) for s in states for j in range(4) if (r>>j)&1 and not (s>>j)&1}
    m=max(s.bit_count() for s in states)
    c=8
    for chosen in range(16):
        cols=0
        for i,r in enumerate(rows):
            if not (chosen>>i)&1: cols|=r
        c=min(c,chosen.bit_count()+cols.bit_count())
    assert m==c
    match_cover+=1; profile[m]+=1

print(json.dumps({'field':'F3[i], i^2=-1','palettes_by_size_and_max_clique':all_hist,'clique_search_nodes':calls,'match_cover_graphs':match_cover,'match_cover_profile':dict(sorted(profile.items()))},indent=2))
