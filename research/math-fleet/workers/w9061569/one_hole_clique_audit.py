import itertools as it
import json
import numpy as np
import sympy as sp
import networkx as nx
from collections import Counter

# The canonical candidate leave: z, d spokes, and d(d-1) ordered pairs.
def leave(d):
    labels = [(i, j) for i in range(d) for j in range(-1,d) if i != j] + [(-1,-1)]
    idx={v:i for i,v in enumerate(labels)}
    cells=[[idx[i,j] for j in range(-1,d) if j!=i] for i in range(d)]
    y=[idx[i,-1] for i in range(d)]
    L=np.zeros((len(labels),len(labels)),dtype=np.int64)
    for c in cells:
        for a,b in it.combinations(c,2): L[a,b]=L[b,a]=1
    for i,j in labels[:-1]:
        a=idx[i,j]; b=idx[j,i] if j>=0 else len(labels)-1
        L[a,b]=L[b,a]=1
    return L,cells,y,labels

counts=Counter(); controls=[]
for d in range(2,13):
    L,cells,y,labels=leave(d); n=len(L); z=n-1
    assert np.all(L.sum(1)==d)
    Q=L@L+L-(d-1)*np.eye(n,dtype=np.int64)
    assert np.all(Q[:,z]==1)
    # Verify the exact characteristic polynomial independently with integer algebra.
    if d>=3:
        t=sp.Symbol('t')
        actual=sp.Matrix(L.tolist()).charpoly(t).as_expr()
        anti=(d-1)*(d-2)//2; sym=d*(d-3)//2
        predicted=(t-d)*(t*t+t+1-d)*((t+1)**3-d*(t+1)**2+1)**(d-1)*(t+2)**anti*t**sym
        assert sp.Poly(actual-predicted,t).is_zero
        counts['characteristic_polynomials']+=1
    # All one-per-cell possible X, up to 6^6. The polynomial constraint is necessary from AL=LA.
    if d<=6:
        for xs in it.product(*cells):
            if any(L[a,b] for a,b in it.combinations(xs,2)): continue
            counts['independent_transversals']+=1
            b=len(set(xs)&set(y))
            c=sum(1 for a in xs if a not in y)
            if np.all(Q[:,xs].sum(axis=1)==d):
                counts['polynomial_compatible_transversals']+=1
                assert c==b*(d-b)+(d-b)*(d-2)
                if d>=4: assert b==d
                counts['full_overlap_transversals']+=int(b==d)
    # Arithmetic factorisations used in the trace argument.
    if d>=4:
        t=sp.Symbol('t'); P=t*(d-t)**2-1
        assert sp.expand(P.subs(t,t*t)-(t**3-d*t-1)*(t**3-d*t+1))==0
        assert sp.rem((t+1)**3-d*(t+1)**2+1,t*t+t+1-d,t)==d*(2-d)
        counts['factor_checks']+=1
    controls.append({'d':d,'n':n,'canonical_leave_only':True})

# Genuine graph controls, all d-clique packings of the leave for atlas graphs
# and the previously recorded cubic sharp-residue graph.
Gs=[g for g in nx.graph_atlas_g() if len(g)>0]
Gs.append(nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9)]))
actual_controls=[]
for g in Gs:
    d=min(dict(g.degree()).values()); n=len(g)
    if d<2 or n!=d*d+1: continue
    A=nx.to_numpy_array(g,nodelist=sorted(g),dtype=np.int64); G=A@A
    if np.any((G-np.diag(np.diag(G)))>1): continue
    L=(G==0).astype(np.int64); np.fill_diagonal(L,0)
    cliques=[c for c in it.combinations(range(n),d) if all(L[a,b] for a,b in it.combinations(c,2))]
    for p in it.combinations(cliques,d):
        if len(set(it.chain.from_iterable(p)))!=d*d: continue
        z=next(iter(set(range(n))-set(it.chain.from_iterable(p))))
        assert np.all(A.sum(1)==d)
        assert np.all(L.sum(1)==d)
        assert all(L[z,list(c)].sum()==1 for c in p)
        assert all(L[np.ix_(c,c2)].sum()==1 for c,c2 in it.combinations(p,2))
        X=set(np.where(A[z])[0]); Y=set(np.where(L[z])[0]); b=len(X&Y)
        assert (d-b)*(d+b-3)==0
        counts['genuine_graph_packings']+=1
        actual_controls.append({'d':d,'n':n,'overlap':b,'leftover':z})

# Exact trace/parity screens: do not assert existence for passing degrees.
passing=[]
for d in range(4,10001):
    from math import isqrt
    dm=isqrt(d-1); dp=isqrt(d+1)
    sm=dm*dm==d-1; sp_=dp*dp==d+1
    trace_possible=False
    if sm and (d-1)%dm==0:
        mult=d*(d-3)//2; diff=-(d-1)//dm
        trace_possible=abs(diff)<=mult and (mult-diff)%2==0
    if sp_ and (d-1)%dp==0:
        mult=(d-1)*(d-2)//2; diff=-(d-1)//dp
        trace_possible=abs(diff)<=mult and (mult-diff)%2==0
    assert trace_possible==(sm and dm%2==1)
    counts['trace_parity_degrees']+=1
    if trace_possible: passing.append(d)
print(json.dumps({'counts':dict(counts),'genuine_positive_controls':actual_controls,'canonical_leave_controls':controls,'degrees_passing_necessary_trace_screen_up_to_10000':passing},indent=2,sort_keys=True))
