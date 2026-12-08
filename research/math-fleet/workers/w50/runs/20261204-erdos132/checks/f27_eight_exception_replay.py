from collections import Counter
from itertools import combinations
import networkx as nx

# Independent field arithmetic via repeated multiplication by t, t^3=t+1.
def digits(a): return (a%3, a//3%3, a//9)
def enc(a): return sum((x%3)*3**i for i,x in enumerate(a))
def add(a,b): return enc(x+y for x,y in zip(digits(a),digits(b)))
def neg(a): return enc(-x for x in digits(a))
def times_t(a):
    x,y,z=digits(a)
    return enc((z,x+z,y))
def mul(a,b):
    out=0
    for k in digits(b):
        for _ in range(k): out=add(out,a)
        a=times_t(a)
    return out
M=[[mul(a,b) for b in range(27)] for a in range(27)]
S=[[add(a,neg(b)) for b in range(27)] for a in range(27)]
assert all(set(M[a])==set(range(27)) for a in range(1,27))
points=list(range(729))
cases=[(0,18851,26247693),(0,19038,2496525),(1,5459,704527),(1,15134,111363),(1,15898,6292253),(1,17483,18892877)]
for form,index,mask in cases:
    palette={d for d in range(1,27) if mask>>(d-1)&1}
    def norm(x,y): return S[M[x][x]][M[2][M[y][y]]] if form else M[x][y]
    def delta(a,b): return norm(S[a//27][b//27], S[a%27][b%27])
    # Deliberately choose norm 1, last point, rather than minimum-neighborhood edge.
    anchor=max(a for a in points if delta(a,0)==1)
    V=[a for a in points if delta(a,0) in palette and delta(a,anchor) in palette]
    graph=nx.Graph(); graph.add_nodes_from(V)
    graph.add_edges_from((a,b) for a,b in combinations(V,2) if delta(a,b) in palette)
    hist=Counter(); large=0
    for c in nx.find_cliques(graph):
        hist[len(c)+2]+=1
        if len(c)+2<16: continue
        large+=1; A=sorted([0,anchor]+c)
        assert all(delta(a,b) in palette for a,b in combinations(A,2))
        safe=[]; counts={}; maxdegrees={}
        for d in sorted(palette):
            g=nx.Graph();g.add_nodes_from(A);g.add_edges_from((a,b) for a,b in combinations(A,2) if delta(a,b)==d)
            counts[d]=g.number_of_edges(); maxdegrees[d]=max(dict(g.degree()).values())
            if g.number_of_edges()<=16 or all(g.subgraph(comp).number_of_edges()<=len(comp) for comp in nx.connected_components(g)):safe.append(d)
        assert len(safe)>=2
        print('LARGE',form,index,'n',len(A),'safe',safe,'counts',counts,'maxdegrees',maxdegrees,'vertices',A,flush=True)
    print('COMPLETE',form,index,'anchor',anchor,'candidate',len(V),'maximal histogram',sorted(hist.items()),'large',large,flush=True)
