"""Exact finite controls for the fixed-trace pronic bulk-pair residual."""
import json
from fractions import Fraction
import networkx as nx
import numpy as np


def polarity(q):
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    g=nx.empty_graph(len(pts))
    for i,x in enumerate(pts):
        for j,y in enumerate(pts[:i]):
            if sum(a*b for a,b in zip(x,y))%q==0:
                g.add_edge(i,j)
    return g


def run():
    counts=dict(graphs=0, binary_degree_graphs=0, graph_residuals=0, diagonal_checks=0,
                trace_checks=0, cross_capacity_checks=0, positive_cross_controls=0,
                tight_positive_cross_controls=0, mixed_triangle_cross_controls=0,
                root_identity_checks=0, modal_profile_checks=0,
                shift_sign_rejections=0, shift_cap_rejections=0, shift_profile_survivors=0)
    examples=[]
    graphs=nx.graph_atlas_g()+[polarity(q) for q in (2,3,5,7)]+[nx.from_graph6_bytes(b'Iu?gqWcCg')]
    for g in graphs:
        N=len(g)
        if N==0: continue
        A=nx.to_numpy_array(g,dtype=np.int64)
        deg=A.sum(axis=1); A2=A@A
        if np.any(A2-np.diag(deg)>1): continue
        d=int(deg.min()); u=deg-d; H=A@u
        T=A*A2; q=T.sum(axis=1); tsum=int(q.sum())
        counts['graphs']+=1
        # Actual triangle/nontriangle edge transport over class cuts and marked cuts.
        masks=[u>0,np.arange(N)%2==0]
        if N<=7:
            masks += [np.array([(m>>i)&1 for i in range(N)],dtype=bool) for m in range(1,1<<(N-1))]
        for mask in masks:
            h=np.flatnonzero(mask); k=np.flatnonzero(~mask)
            cross=int(A[np.ix_(h,k)].sum()); tri=int(T[np.ix_(h,k)].sum())
            low=int(q[k].sum()); bad=int((deg[h]-q[h]).sum())
            assert tri<=low and cross-tri<=bad and cross<=low+bad
            counts['cross_capacity_checks']+=1
            counts['positive_cross_controls']+=int(cross>0)
            counts['tight_positive_cross_controls']+=int(cross>0 and cross==low+bad)
            counts['mixed_triangle_cross_controls']+=int(0<tri<cross)
            if cross>0 and cross==low+bad and 0<tri<cross and len(examples)<3:
                examples.append(dict(order=N,cross=cross,triangle_cross=tri,low_triangle=low,high_nontriangle=bad))
        if u.max()>1: continue
        counts['binary_degree_graphs']+=1
        I=np.eye(N,dtype=np.int64); J=np.ones((N,N),dtype=np.int64)
        M=d*I-A2-A; F=J+M
        assert int(np.trace(A@F))==-tsum
        assert int(np.trace(A2@F))==d*(N-int(u.sum()))-tsum
        assert np.array_equal(np.diag(F@F),N-d*d-d*u-H+2*q-u)
        for t in (0,1,2,3,4):
            for L in (0,1,d//2,d+1):
                # Scale R by two to avoid rational matrix arithmetic.
                R=2*(F@F-L*F)+(t+1)*(A@F+F@A)
                poly=2*(M@M-L*M)+(t+1)*(A@M+M@A)
                corr=2*(J@J+J@M+M@J-L*J)+(t+1)*(A@J+J@A)
                assert np.array_equal(R,poly+corr)
                expected=2*(N-d*d-d*u-H-u+(1-t)*q-L*(1-u))
                assert np.array_equal(np.diag(R),expected)
                trace=2*int(np.trace(A@F@F))+2*L*tsum+2*(t+1)*(d*(N-int(u.sum()))-tsum)
                assert int(np.trace(A@R))==trace
                counts['graph_residuals']+=1; counts['diagonal_checks']+=N; counts['trace_checks']+=1
    for t in range(0,31):
        for x in range(-40,41):
            c=x*(t-x)
            for d in (1,6,42,100,1000):
                m=d-x*x-x; L=d+c
                assert x*m*(m-L)==-(t+1)*x*x*m
                counts['root_identity_checks']+=1
    for t in range(2,201):
        rho=Fraction(1,2*(t-1))
        for a in range(1,t+1):
            b=t+1-a
            p=rho/(4*a); q=rho/(4*b)
            assert p>0 and q>0 and a*p==b*q==rho/4 and 2*a*p+2*b*q==rho
            counts['modal_profile_checks']+=1
            if a<b:
                counts['shift_sign_rejections']+=1
            elif 2*(t-1)*(a-b)**2>t**3:
                counts['shift_cap_rejections']+=1
            else:
                counts['shift_profile_survivors']+=1
            if t>=5 and b==1:
                assert 2*(t-1)*(a-b)**2>t**3
    return dict(counts=counts,tight_mixed_controls=examples,passed=True,
                scope='Exact integer graph ledgers and rational scalar profiles. Overlapping marked small controls; not large near-band realizations.')

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
