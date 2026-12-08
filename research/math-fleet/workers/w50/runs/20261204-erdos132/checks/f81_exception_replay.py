"""Independent F81 arithmetic, full fixed-edge maximal cliques for exceptions."""
import itertools
import networkx as nx
Q=81

def digits(a):
    return tuple(a//3**i%3 for i in range(4))

def pack(v):
    return sum((x%3)*3**i for i,x in enumerate(v))

def sub(a,b):
    return pack(x-y for x,y in zip(digits(a),digits(b)))

def mul(a,b):
    # Horner multiplication: t^4=1-t.
    x=digits(a); z=(0,0,0,0)
    for c in reversed(digits(b)):
        w=z[3]
        z=tuple((v+c*u)%3 for v,u in zip((w,z[0]-w,z[1],z[2]),x))
    return pack(z)

M=[[mul(a,b) for b in range(Q)] for a in range(Q)]
S=[[sub(a,b) for b in range(Q)] for a in range(Q)]
pts=list(itertools.product(range(Q),repeat=2))
def d(a,b):return M[S[a[0]][b[0]]][S[a[1]][b[1]]]
for p in [(1,2,42,43,44),(1,2,42,44,76)]:
    a=(0,0); b=(1,1)
    C=[x for x in pts if d(a,x) in p and d(b,x) in p]
    G=nx.Graph();G.add_nodes_from(C);G.add_edges_from((x,y) for x,y in itertools.combinations(C,2) if d(x,y) in p)
    count=0; min_safe=len(p); max_n=0
    for cl in nx.find_cliques(G):
        A=[a,b]+cl;n=len(A)
        if n<11:continue
        count+=1;max_n=max(max_n,n)
        safe=[]; counts={}
        for h in p:
            H=nx.Graph();H.add_nodes_from(A);H.add_edges_from((x,y) for x,y in itertools.combinations(A,2) if d(x,y)==h)
            counts[h]=H.number_of_edges()
            if H.number_of_edges()<=11 or all(H.subgraph(c).number_of_edges()<=len(c) for c in nx.connected_components(H)):safe.append(h)
        min_safe=min(min_safe,len(safe))
        print('maximal',p,'n',n,'counts',counts,'safe',safe)
    assert min_safe>=2, (p,min_safe)
    print('COMPLETE',p,'common',len(C),'large',count,'max',max_n,'minimum_safe',min_safe)
