import json
import networkx as nx
import numpy as np

counts = dict(graphs=0, profiles=0, three_nonempty=0, square_high_average=0,
              equality=0, positive_penalty=0, positive_delta=0, cauchy=0,
              polarity_graphs=0, hypothetical_small_middle_excluded=0)
examples=[]

def check(G, label):
    N=len(G)
    if not N: return
    A=nx.to_numpy_array(G,dtype=np.int64)
    P=A@A
    off=P.copy();np.fill_diagonal(off,0)
    if off.max()>1: return
    L=(P==0).astype(np.int64);np.fill_diagonal(L,0)
    g=A.sum(1); counts['graphs']+=1
    for D in range(max(1,int(g.max())-1),int(g.min())+2):
        x=g-D; assert np.max(np.abs(x))<=1
        H=x==1;C=x==-1;M=x==0
        h,l,m=map(lambda a:int(a.sum()),(H,C,M)); delta=h-l;r=N-D*D
        y=A@x-(1-x); R=int(y@y)
        eHM=int(L[np.ix_(H,M)].sum());eMM=int(L[np.ix_(M,M)].sum())//2;eHH=int(L[np.ix_(H,H)].sum())//2
        penalty=4*eHM+2*eMM+8*eHH
        assert R+penalty==delta**2+(r-2*D)*delta+2*h*r-3*h+l+m*(D+r)
        assert int(y.sum())==(D+1)*delta-m
        assert N*R>=((D+1)*delta-m)**2
        counts['profiles']+=1; counts['cauchy']+=1
        counts['three_nonempty']+=int(min(h,l,m)>0)
        counts['positive_penalty']+=int(penalty>0)
        counts['positive_delta']+=int(delta>0)
        if r==0 and delta>=0 and D>=2:
            counts['square_high_average']+=1
            assert D**2*(m*(D+1)-D**2)>=2*(D+1)*delta*(D**2-m)+(2*D+1)*delta**2+m*m
            assert m>=D
            if delta>0: assert m>D
            if m==D:
                assert delta==0 and R==m and penalty==0
                assert set(y)<= {-1,0}
                counts['equality']+=1
                examples.append(dict(label=label,D=D,h=h,l=l,m=m,edges=sorted([list(e) for e in G.edges()]),residual=list(map(int,y))))

for i,G in enumerate(nx.graph_atlas_g()):check(G,f'atlas_{i}')
# Orthogonal polarity graphs: exact arithmetic over prime fields.
for q in (2,3,5,7,11):
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    G=nx.Graph();G.add_nodes_from(range(len(pts)))
    for i,p in enumerate(pts):
        for j in range(i):
            if sum(a*b for a,b in zip(p,pts[j]))%q==0:G.add_edge(i,j)
    check(G,f'polarity_{q}');counts['polarity_graphs']+=1
# All hypothetical small-middle square-order histograms up to D=100,
# with delta>=0 and the handshake parity. No graph existence assumed.
for D in range(2,101):
    N=D*D
    for m in range(D+1):
        for delta in range((N-m)%2,N-m+1,2):
            if (D*N+delta)%2:continue
            if m==D and delta==0:continue
            # Cauchy alone rules out positive delta; integer R>=m handles delta=0.
            if delta:
                assert D**2*(m*(D+1)-D**2)<2*(D+1)*delta*(D**2-m)+(2*D+1)*delta**2+m*m
            else:
                assert m*(D+1)-D**2<m
            counts['hypothetical_small_middle_excluded']+=1
print(json.dumps(dict(counts=counts,equality_controls=examples),indent=2,sort_keys=True))
