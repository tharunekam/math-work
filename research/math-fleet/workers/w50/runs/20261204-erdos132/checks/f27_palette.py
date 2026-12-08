"""Exhaust normalized nonzero palettes of size <=3 over F_27, exact bitset clique search."""
from itertools import combinations
from collections import Counter
import json
q=27
D=[(a%3,a//3%3,a//9) for a in range(q)]

def add(a,b): return sum(((x+y)%3)*3**i for i,(x,y) in enumerate(zip(D[a],D[b])))
def neg(a): return sum((-x%3)*3**i for i,x in enumerate(D[a]))
def mul(a,b):
    c=[0]*5
    for i,x in enumerate(D[a]):
        for j,y in enumerate(D[b]): c[i+j]+=x*y
    for k in (4,3):
        c[k-2]+=c[k]; c[k-3]+=c[k]
    return sum((c[i]%3)*3**i for i in range(3))
A=[[add(a,b) for b in range(q)] for a in range(q)]
M=[[mul(a,b) for b in range(q)] for a in range(q)]
N=[neg(a) for a in range(q)]
S=[[A[a][N[b]] for b in range(q)] for a in range(q)]
assert all(len(set(M[a]))==q for a in range(1,q))
ns=next(d for d in range(1,q) if d not in {M[a][a] for a in range(1,q)})
pts=[(x,y) for x in range(q) for y in range(q)]

def norm(x,y,kind):
    if kind=='split': return M[x][y]
    if kind=='anisotropic': return S[M[x][x]][M[ns][M[y][y]]]
    return M[x][x]

def max_through_origin(adj, mask):
    best=1; nodes=0
    def dfs(P,n):
        nonlocal best,nodes
        nodes+=1; best=max(best,n)
        while P and n+P.bit_count()>best:
            b=P&-P; i=b.bit_length()-1; P^=b
            dfs(P&adj(i),n+1)
    dfs(mask,1)
    return best,nodes

hist={}; calls=0; exceptional={}
for kind in ('split','anisotropic','rank_one'):
    rows=[[0]*q for _ in pts]
    for i,(x,y) in enumerate(pts):
        for j,(u,v) in enumerate(pts):
            if i!=j: rows[i][norm(S[x][u],S[y][v],kind)]|=1<<j
    h={}; ex=[]
    for k in (1,2,3):
        H=Counter()
        for tail in combinations(range(2,q),k-1):
            pal=(1,)+tail
            def adj(i): return sum(rows[i][d] for d in pal)
            m,c=max_through_origin(adj,adj(0)); calls+=c; H[m]+=1
            assert m<=(3 if k==1 else (9 if k==2 else 11))
            if k==3 and m>9: ex.append((pal,m))
        h[k]=dict(sorted(H.items()))
    hist[kind]=h; exceptional[kind]=ex
print(json.dumps({'field':'F3[t]/(t^3-t-1)','nonsquare_encoding':ns,'normalized_palettes_per_form':326,'clique_search_nodes':calls,'histograms':hist,'three_palette_above_nine':exceptional},indent=2))
