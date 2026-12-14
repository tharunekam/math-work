"""Integer C4-free graph trade ledgers; exact rational partition and gap checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
import networkx as nx

def polarity(q):
    pts=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    G=nx.Graph();G.add_nodes_from(range(len(pts)))
    for i,j in combinations(range(len(pts)),2):
        x,y=pts[i],pts[j]
        if (x[0]*y[2]+x[2]*y[0]-2*x[1]*y[1])%q==0:G.add_edge(i,j)
    return G

def run():
    out=Counter(); controls={}; graphlist=list(nx.graph_atlas_g())+[polarity(q) for q in (3,5,7,11)]+[nx.from_graph6_bytes(b'Iu?gqWcCg')]
    for G in graphlist:
        n=len(G)
        if n<2:continue
        A=[set(G.neighbors(v)) for v in range(n)]
        if any(len(A[u]&A[v])>1 for u,v in combinations(range(n),2)):continue
        L=[{w for w in range(n) if w!=v and not (A[v]&A[w])} for v in range(n)]
        d=list(map(len,A));out['graphs']+=1;out['irregular']+=len(set(d))>1
        for D in sorted(set(d)):
            H0={v for v in range(n) if d[v]==D};Hclean={v for v in H0 if not L[v]}
            for H in [H0]+([Hclean] if Hclean and Hclean!=H0 else []):
                t=[len(A[x]&H) for x in range(n)]
                for g in sorted(set(d)):
                    if g>=D:continue
                    r=D-g;K=[v for v in range(n) if d[v]==g]
                    if len(K)<2:continue
                    out['degree_class_pairs']+=1
                    T={v:Counter({**{x:1 for x in L[v]},v:r}) for v in K}
                    R={v:{z:len(L[z]&A[v]) for z in H} for v in K}; E={v:sum(R[v].values()) for v in K}
                    for v in K:
                        assert all(sum(T[v][x] for x in A[z])==r+R[v][z] for z in H)
                    for v,w in combinations(K,2):
                        X=T[v]-T[w];Y=T[w]-T[v];a,b=X.total(),Y.total()
                        assert not X.keys()&Y.keys()
                        m=sum(t[x]*f for x,f in X.items());k=sum(t[y]*f for y,f in Y.items())
                        assert m-k==E[v]-E[w]
                        c=sum(f*j*len(A[x]&A[y]&H) for x,f in X.items() for y,j in Y.items())
                        assert c<=a*b and m<=c+E[v] and k<=c+E[w]
                        out['vertex_pairs']+=1;out['gap_above_one']+=r>1
                        exact=E[v]==E[w]==0;out['exact_trade_pairs']+=exact
                        nontrivial=a>0 and b>0 and m>0 and k>0
                        if r==1:
                            for X0,Y0,u in [(X,Y,v),(Y,X,w)]:
                                for x in X0:
                                    assert t[x]<=Y0.total()+sum(R[u][z] for z in A[x]&H)
                                    out['coordinate_checks']+=1
                        if exact and nontrivial:
                            out['nontrivial_exact']+=1;out['sharp_exact']+=m==a*b
                            if m==a*b and H==Hclean and min(a,b)>=2 and 'clean_sharp' not in controls:
                                controls['clean_sharp']=dict(n=n,D=D,g=g,v=v,w=w,H=sorted(H),a=a,b=b,m=m,k=k,ev=E[v],ew=E[w],graph6=nx.to_graph6_bytes(G,header=False).decode().strip())
                            if H==Hclean and min(a,b)>=3 and 'clean_large' not in controls:
                                controls['clean_large']=dict(n=n,D=D,g=g,v=v,w=w,H=sorted(H),a=a,b=b,m=m,k=k,ev=E[v],ew=E[w])
                        if not exact and nontrivial:
                            out['nontrivial_robust']+=1
                            if m==a*b+E[v] or k==a*b+E[w]:
                                out['sharp_robust']+=1
                                if 'robust' not in controls:controls['robust']=dict(n=n,D=D,g=g,v=v,w=w,H=sorted(H),a=a,b=b,m=m,k=k,c=c,ev=E[v],ew=E[w],graph6=nx.to_graph6_bytes(G,header=False).decode().strip())
                        # Apply exact finite threshold for every positive integer s,delta with s>=2delta.
                        for s in range(2,max(t,default=0)+1):
                            hv=sum(f for x,f in T[v].items() if t[x]<s);hw=sum(f for x,f in T[w].items() if t[x]<s)
                            ev=E[v]+s*hv;ew=E[w]+s*hw
                            assert s*a<=a*b+ev and s*b<=a*b+ew
                            for delta in range(1,s//2+1):
                                if max(ev,ew)<=delta**2:
                                    assert (a<delta and b<delta) or (a>=s-delta and b>=s-delta)
                                    out['actual_threshold_checks']+=1
        # Row-pair variance identity on a deterministic family of partitions.
        for k in range(1,min(5,n)+1):
            cells=[[v for v in range(n) if v%k==j] for j in range(k)]
            left=sum((Q(sum(x in L[v] for v in S)*(len(S)-sum(x in L[v] for v in S)),len(S)) for S in cells for x in range(n)),Q(0))
            right=sum((Q(sum(len(L[v]^L[w]) for v in S for w in S),2*len(S)) for S in cells),Q(0))
            assert left==right;out['partition_variance_checks']+=1
    # Finite robust dichotomy and class mixing inequalities, no float arithmetic.
    for a,b,s,delta in product(range(21),range(21),range(2,21),range(1,11)):
        if 2*delta>s:continue
        ev=max(0,s*a-a*b);ew=max(0,s*b-a*b)
        if max(ev,ew)<=delta**2:
            assert (a<delta and b<delta) or (a>=s-delta and b>=s-delta)
            out['scalar_threshold_checks']+=1
    for c in product(range(7),repeat=4):
        t=sum(c);m=max(c)
        for bad in range(7):
            n=t+bad
            if not n:continue
            U=Q(t*t-sum(x*x for x in c),n);M=n-m
            assert M-2*bad<=U<=2*M
            out['class_mixing_checks']+=1
    return dict(counts=dict(out),controls=controls,passed=True)
if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
