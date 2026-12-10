import json
import networkx as nx
import numpy as np

c=dict(graphs=0,odd_vertices=0,even_center_profiles=0,high_residual_checks=0,
       square_controls=0,sharp_odd_ledger=0,parameter_checks=0,
       surviving_arithmetic_profiles=0,excluded_beyond_base=0)
for G in nx.graph_atlas_g():
    N=len(G)
    if not N: continue
    A=nx.to_numpy_array(G,dtype=np.int64);P=A@A
    off=P.copy();np.fill_diagonal(off,0)
    if off.max()>1:continue
    L=(P==0).astype(np.int64);np.fill_diagonal(L,0)
    ell=L.sum(1);g=A.sum(1);c['graphs']+=1
    odd=g%2==1
    assert np.all(ell[odd]>=1);c['odd_vertices']+=int(odd.sum())
    for D in range(max(2,int(g.max())-1),int(g.min())+2):
        if D%2:continue
        x=g-D;r=N-D*D;H=x==1;M=x==0;C=x==-1
        h,l,m=map(lambda a:int(a.sum()),(H,C,M));delta=h-l
        y=A@x-(1-x);R=int(y@y)
        assert np.all(y[H]<=r-1)
        c['even_center_profiles']+=1;c['high_residual_checks']+=h
        # z=y-r on H, y elsewhere, so the pointwise integer inequality applies at all radii.
        z=y-r*H
        assert int(z@z)>=int(z.sum())+2*h
        c['sharp_odd_ledger']+=int(int(z@z)==int(z.sum())+2*h)
        if r==0 and delta>=0:
            assert m*(D+3)>=2*N+(3*D+4)*delta-delta*delta
            assert m*(D+3)>=2*N
            c['square_controls']+=1
# If m<=2D, Cauchy forces delta<=D, so a finite scan over delta<=D+1
# tests every potentially admissible low-middle profile; delta>D cannot pass Cauchy.
for D in range(4,502,2):
    N=D*D
    for m in range(2*D+1):
        for delta in range((N-m)%2,D+2,2):
            if (D*N+delta)%2:continue
            base=2*(D+1)*delta*(N-m)+(2*D+1)*delta**2+m*m<=N*(m*(D+1)-N)
            if delta==0:base=base and m>=D
            parity=m*(D+3)>=2*N+(3*D+4)*delta-delta*delta
            c['parameter_checks']+=1
            if base:
                assert delta<=D
                if not parity:c['excluded_beyond_base']+=1
                else:
                    assert m*(D+3)>=2*N+(2*D+4)*delta
                    assert delta==0
                    c['surviving_arithmetic_profiles']+=1
print(json.dumps(c,indent=2,sort_keys=True))
