"""Exact integer audit of signed fifth-moment support and trace identities.
Graph controls are not claimed to realize the asymptotic spectral hypotheses.
"""
import json
import math
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp


def polarity(q):
    points = [(1,b,c) for b in range(q) for c in range(q)] + [(0,1,c) for c in range(q)] + [(0,0,1)]
    g = nx.Graph()
    g.add_nodes_from(range(len(points)))
    g.add_edges_from((i,j) for i,p in enumerate(points) for j,r in enumerate(points) if i<j and sum(a*b for a,b in zip(p,r))%q==0)
    return g


def controls():
    yield from (g for g in nx.graph_atlas_g() if len(g)>1)
    for q in [2,3,5,7,11]:
        yield polarity(q)
    # Same-sign quadratic control: two triangles connected by three paths of length three.
    g=nx.Graph([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)])
    for i in range(3): g.add_edges_from([(i,6+2*i),(6+2*i,7+2*i),(7+2*i,3+i)])
    yield g
    yield nx.hoffman_singleton_graph()
    yield nx.petersen_graph()
    for n in range(5,31): yield nx.cycle_graph(n)


def main():
    counts=Counter()
    band=[]
    for g in controls():
        A=nx.to_numpy_array(g,dtype=np.int64)
        n=len(A); A2=A@A
        if np.max(A2-np.diag(np.diag(A2)))>1: continue
        counts['C4_free']+=1
        deg=A.sum(axis=1); d=int(min(deg)); u=deg-d
        if d<1 or max(u)>1: continue
        counts['two_degree']+=1
        I=np.eye(n,dtype=np.int64); J=np.ones((n,n),dtype=np.int64)
        P=A2+A-(d-1)*I; F=J-P
        Q=J+d*I-A2
        q=(A*A2).sum(axis=1); h=A@u
        s=n-1-d*d
        assert np.all(abs(F)<=1)
        assert np.all((F!=0).sum(axis=1)==s-d*u-h+2*q+u)
        assert np.all((F!=0).sum(axis=1)<=s+2*q+u)
        direct=int(np.trace(A@F@F))
        expanded=int(np.trace(A@P@P))-2*int(np.trace(A@J@P))+int(np.trace(A@J@J))
        assert direct==expanded
        counts['trace_checks']+=1
        counts['positive_trace']+=int(direct>0)
        local_sum=0; q_sum=0
        for v in range(n):
            support=np.flatnonzero(F[:,v]); t=len(support); M=int(A[np.ix_(support,support)].sum())
            val=int(F[:,v]@A@F[:,v])
            assert val<=M
            assert M*M<=t*(t*t-t+M)
            a=math.isqrt(t)+(math.isqrt(t)**2!=t)
            assert M<=t*(a+1)
            local_sum+=M
            counts['row_caps']+=1
            counts['strict_row_caps']+=int(val<M)
            if 25*int(q[v])<=d and 5*t<=3*d:
                # Verify exact rational upper bound M <= 12/25*d^(3/2)+3d/5.
                L=25*M-15*d
                assert L<=0 or L*L<=144*d**3
                counts['good_support_caps']+=1
            if t<=3*d:
                L=M-3*d
                assert L<=0 or L*L<=36*d**3
                counts['bad_support_caps']+=1
            qs=np.flatnonzero(Q[:,v]); q_sum+=int(A[np.ix_(qs,qs)].sum())
        assert direct<=local_sum
        counts['strict_signed_vs_closed_support']+=int(local_sum<q_sum)
        if n in [d*d+d//2,d*d+d//2+1]:
            band.append(dict(n=n,d=d,triangle_walks=int(sum(q)),signed_trace=direct,support_cap=local_sum))
        if n==12 and nx.is_connected(g) and d==2 and sorted(deg.tolist())==[2]*6+[3]*6:
            x=sp.Symbol('x'); cp=sp.Matrix(A.tolist()).charpoly(x).as_expr()
            if sp.rem(cp,x*x-3*x+1,x)==0: counts['genuine_same_sign_control']+=1
    # Scalar auxiliary regression, no graph realization asserted.
    for x in range(1,201):
        d=x*x
        for t in sorted({0,1,3*d//5,3*d, min(3*d,3*d//5+1), d//2,d}):
            if t<0: continue
            # largest integer M satisfying M^2 <= t*(t^2+M)
            M=(t+math.isqrt(t*t+4*t**3))//2
            assert M*M<=t*(t*t+M)
            assert (M+1)**2>t*(t*t+M+1)
            a=math.isqrt(t)+(math.isqrt(t)**2!=t)
            assert M<=t*(a+1)
            if 5*t<=3*d: assert 25*M<=12*x**3+15*x*x
            if t<=3*d: assert M<=6*x**3+3*x*x
            counts['scalar_caps']+=1
    l,p,N,w,z,d=sp.symbols('l p N w z d')
    assert sp.expand(l*p*p-2*N*w*l*p+N*N*w*l-l*(p-N)**2-(1-w)*l*(2*N*p-N*N))==0
    assert sp.expand((z*z+z-(d-1))**2-(z*z-d)**2-2*(z*z-d)*(z+1)-(z+1)**2)==0
    counts['symbolic_identities']=2
    return {'passed':True,'counts':dict(counts),'nearest_band_controls':band}

if __name__=='__main__': print(json.dumps(main(),sort_keys=True,indent=2))
