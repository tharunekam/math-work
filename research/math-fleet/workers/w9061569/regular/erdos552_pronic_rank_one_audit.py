"""Exact finite controls for the diagonal and rank-one quarter-lattice argument.
The asymptotic spectral/weak-limit theorem itself is mathematical, not a finite test.
"""
import json
from fractions import Fraction as F
from math import isqrt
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
    cnt=dict(graphs=0,consecutive_degree=0,irregular_consecutive=0,diagonal_checks=0,
             strict_diagonal=0,signless_checks=0,positive_signless=0,regular_centering=0,
             quarter_entry_checks=0,cluster_checks=0,scalar_cap_checks=0,
             opposite_product_checks=0,opposite_product_equalities=0,chord_checks=0)
    controls=[]; eq=[]; tr=lambda X:int(np.trace(X))
    for g in nx.graph_atlas_g()+[polarity(q) for q in (2,3,5,7)]+[nx.from_graph6_bytes(b'Iu?gqWcCg')]:
        n=len(g)
        if not n: continue
        A=nx.to_numpy_array(g,dtype=np.int64).astype(object); A2=A@A
        deg=A.sum(axis=1); d=int(min(deg)); u=deg-d
        if np.any(A2-np.diag(deg)>1): continue
        cnt['graphs']+=1
        if max(u)>1: continue
        cnt['consecutive_degree']+=1; cnt['irregular_consecutive']+=int(max(u)>0)
        I=np.eye(n,dtype=np.int64).astype(object); J=np.ones((n,n),dtype=object)
        B=d*I-A2; Q=J+B; AQ=A@Q; Q2=Q@Q; s=Q.sum(axis=1); tri=np.diag(A@A2)
        assert np.all((Q==0)|(Q==1))
        assert np.array_equal(np.diag(AQ),deg-tri) and np.array_equal(np.diag(Q2),s)
        lower=int((np.diag(AQ)*np.diag(Q2)).sum()); mixed=tr(AQ@Q2)
        assert mixed>=lower>=0
        cnt['diagonal_checks']+=1; cnt['strict_diagonal']+=int(mixed>lower)
        for x in [np.ones(n,dtype=object),np.array([(-1)**i for i in range(n)],dtype=object),np.arange(n,dtype=object)-n//2,np.array([1 if i%4 else -3 for i in range(n)],dtype=object)]:
            actual=int((Q*(x[:,None]+x[None,:])**2).sum())
            assert actual==2*int((s*x*x).sum())+2*int(x@Q@x)>=0
            cnt['signless_checks']+=1; cnt['positive_signless']+=int(actual>0)
        for a in (2,3,4):
            S=Q2+2*(a-1)*AQ; c4=12*a-3
            E4=4*S-c4*J-4*(2*a-1)*d*I
            assert np.all(E4*E4>=1)
            cnt['quarter_entry_checks']+=n*n
            if max(u)==0:
                # Exact regular correction to the principal mode; no rounding.
                q0=n+d-d*d; b0=d-d*d
                p0=q0*q0+2*(a-1)*d*q0
                r0=b0*b0+2*(a-1)*d*b0
                assert np.array_equal(n*(S-(B@B+2*(a-1)*A@B)),(p0-r0)*J)
                cnt['regular_centering']+=1
        if n in (d*d+d//2,d*d+d//2+1) and d>=2:
            controls.append(dict(n=n,d=d,graph6=nx.to_graph6_bytes(g,header=False).decode().strip(),mixed=mixed,diagonal_lower=lower))
    for h in range(1,101):
        for a in range(2,31):
            d=h*(h+1); k=2*(a-1)
            xs=[h,-h-1,h+a,-h+a-1]
            want=[-(2*a-1)*h,(2*a-1)*(h+1),-a**4+2*a**3+h*(-2*a**3+6*a*a-4*a+1),-a**4+4*a**3-6*a*a+4*a-1+h*(2*a**3-6*a*a+4*a-1)]
            for x,y in zip(xs,want):
                g=d-x*x
                assert g*g+k*x*g-(2*a-1)*d==y
                cnt['cluster_checks']+=1
    for a in range(2,1001):
        mixed=F(39,8)-a-F(1,4*(a-1)); lower=F(3,2)*(1-F(1,4*(a-1)))
        assert (mixed<lower)==(a>=4)
        cnt['scalar_cap_checks']+=1
    for u in range(3,2001,4):
        for v in range(3,2001,4):
            w=isqrt(u*v)
            if w*w!=u*v or w%4!=1: continue
            assert w>=9
            cnt['opposite_product_checks']+=1
            if w==9:
                assert (u,v) in ((3,27),(27,3)); eq.append([u,v]); cnt['opposite_product_equalities']+=1
    for a in range(1,21):
        for b in range(1,21):
            for x in range(-40,41):
                if x<=-b or x>=a:
                    assert x*x>=a*b+(a-b)*x
                    cnt['chord_checks']+=1
    # Exact saturation of quarter-lattice arithmetic, scaled by sqrt(3)/2.
    y=[1,1,1,-3]; xx=[[F(3,4)*i*j for j in y] for i in y]
    assert sum(y)==0 and F(3,4)*sum(i*i for i in y)/len(y)==F(9,4)
    for a in (2,3,4):
        center=3*a-F(3,4)
        assert all((center+z).denominator==1 and center+z>=0 for row in xx for z in row)
    assert min(F(3,4)*(i+j)**2 for i in y for j in y)==3
    return dict(passed=True,counts=cnt,near_band_controls=controls,equality_pairs=eq,
                synthetic_quarter_lattice={'scaled_values':y,'scale_square':'3/4','variance':'9/4','minimum_edge_sum_square':'3'},
                scope='Exact integer and rational finite identities, not large asymptotic graph realizations. Graph collections overlap prior audits.')

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
