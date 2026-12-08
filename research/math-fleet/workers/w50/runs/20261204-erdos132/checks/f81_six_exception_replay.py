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
for p in [(1, 2, 4, 42, 43, 44), (1, 2, 6, 42, 43, 44), (1, 2, 8, 42, 43, 44), (1, 2, 11, 42, 43, 44), (1, 2, 14, 42, 43, 44), (1, 2, 15, 42, 43, 44), (1, 2, 30, 42, 43, 44), (1, 2, 31, 42, 43, 44), (1, 2, 32, 42, 43, 44), (1, 2, 42, 43, 44, 75), (1, 2, 42, 43, 44, 76), (1, 2, 42, 44, 75, 76)]:
    a=(0,0); b=(1,1)
    C=[x for x in pts if d(a,x) in p and d(b,x) in p]
    G=nx.Graph();G.add_nodes_from(C);G.add_edges_from((x,y) for x,y in itertools.combinations(C,2) if d(x,y) in p)
    count=0; min_rare=len(p); max_n=0; tested=0; bad=0
    for cl in nx.find_cliques(G):
        n=len(cl)+2
        if n<11:continue
        count+=1;max_n=max(max_n,n)
        for k in range(9,len(cl)+1):
            for subset in itertools.combinations(cl,k):
                A=[a,b]+list(subset)
                counts={h:0 for h in p}
                for x,y in itertools.combinations(A,2): counts[d(x,y)]+=1
                if not all(counts.values()):continue
                tested+=1
                rare=sum(0<v<=len(A) for v in counts.values())
                min_rare=min(min_rare,rare)
                if rare<2:
                    bad+=1
                    print('COUNTEREXAMPLE',p,A,counts)
    print('COMPLETE',p,'common',len(C),'large',count,'max',max_n,'tested',tested,'minimum_rare',min_rare,'bad',bad)
    assert bad==0
