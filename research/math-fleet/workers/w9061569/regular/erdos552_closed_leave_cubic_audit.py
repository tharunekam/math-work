"""Exact controls for the pronic closed-leave cubic and mixed-cubic obstructions.
No floating-point spectral decisions are used. Profile counts are arithmetic,
not realizations of the asymptotic graph hypotheses.
"""
from fractions import Fraction as F
import json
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
    count=dict(graphs=0, irregular=0, consecutive_degree=0, positive_cube=0,
               positive_mixed_cube=0, exact_trace_expansions=0,
               regular_centering=0, near_band=0, rank_two_correction_checks=0,
               profile_checks=0, signed_reject=0, cube_reject=0,
               mixed_cube_reject=0, survivors=0, shift_identity_checks=0)
    examples=[]; profiles=[]
    graphs=nx.graph_atlas_g()+[polarity(q) for q in (2,3,5,7)]+[nx.from_graph6_bytes(b'Iu?gqWcCg')]
    tr=lambda X:int(np.trace(X))
    for g in graphs:
        n=len(g)
        if not n: continue
        A=nx.to_numpy_array(g,dtype=np.int64).astype(object)
        A2=A@A; deg=A.sum(axis=1)
        if np.any(A2-np.diag(deg)>1): continue
        d=int(min(deg)); u=deg-d
        count['graphs']+=1; count['irregular']+=int(max(u)>0)
        if max(u)>1: continue
        count['consecutive_degree']+=1
        I=np.eye(n,dtype=np.int64).astype(object); J=np.ones((n,n),dtype=object)
        B=d*I-A2; Q=B+J; B2=B@B; B3=B2@B; Q3=Q@Q@Q
        assert np.all((Q==0)|(Q==1))
        assert np.array_equal(Q.sum(axis=1), n+d-d*d-d*u-A@u)
        assert tr(Q3)>=0 and tr(A@Q3)>=0
        count['positive_cube']+=int(tr(Q3)>0)
        count['positive_mixed_cube']+=int(tr(A@Q3)>0)
        assert tr(Q3)==tr(B3)+3*int(B2.sum())+3*n*int(B.sum())+n**3
        assert tr(A@Q3)==tr(A@B3)+3*int((A@B2).sum())+2*n*int((A@B).sum())+int(A.sum())*int(B.sum())+n*n*int(A.sum())
        count['exact_trace_expansions']+=2
        # For regular graphs this correction cancels the principal mode exactly.
        if max(u)==0:
            q0=n+d-d*d; b0=d-d*d
            assert tr(Q3)-tr(B3)==q0**3-b0**3
            assert tr(A@Q3)-tr(A@B3)==d*(q0**3-b0**3)
            count['regular_centering']+=1
        # Algebraic rank-two centering of arbitrary unit rational direction e_i:
        # C=(I-P)B(I-P), Q-C need not rank two in general; use exact B minus
        # one diagonal-mode rank-one shift, which is the rank-two ledger.
        # Here the shifted matrix need not represent the nonprincipal spectrum.
        for i in range(min(n,3)):
            P=np.zeros((n,n),dtype=object); P[i,i]=1
            R=Q-(B-int(B[i,i])*P)
            assert np.array_equal(R,J+int(B[i,i])*P)
            for j in range(n):
                if j!=i: assert all(R[k,j]==1 for k in range(n))
            count['rank_two_correction_checks']+=1
        if n in (d*d+d//2,d*d+d//2+1) and d>=2:
            count['near_band']+=1
            examples.append(dict(n=n,d=d,high=int(sum(u)),cube=tr(Q3),mixed_cube=tr(A@Q3),graph6=nx.to_graph6_bytes(g,header=False).decode().strip()))
    for h in range(1,51):
        for a in range(1,21):
            for c in range(1,21):
                d=h*(h+1)
                assert d-(h+a)**2==(1-2*a)*h-a*a
                assert d-(-h+c-1)**2==(2*c-1)*h-(c-1)**2
                count['shift_identity_checks']+=2
    for t in range(2,201):
        rho=F(1,2*(t-1))
        for a in range(1,t+1):
            c=t+1-a; p=rho/(4*a); q=rho/(4*c)
            u=(1-p-q+q-p)/2; v=(1-p-q-q+p)/2
            assert u+p==v+q and a*p==c*q
            C=u-v+p*(1-2*a)**3+q*(2*c-1)**3
            assert C==-a*p*(a-c)*(8*(a+c)-12)
            count['profile_checks']+=1
            if a<c:
                count['signed_reject']+=1
            elif C<0:
                assert a>c
                count['cube_reject']+=1
            else:
                assert a==c and t==2*a-1 and p==q==F(1,16*a*(a-1))
                M=F(27,8)+1-2*p-2*p*(2*a-1)**3
                assert M==F(39,8)-a-F(1,4*(a-1))
                if M<0:
                    assert a>=5
                    count['mixed_cube_reject']+=1
                else:
                    assert a in (2,3,4)
                    count['survivors']+=1
                    profiles.append(dict(t=t,a=a,p=str(p),rho=str(rho),mixed_limit=str(M)))
    assert [x['t'] for x in profiles]==[3,5,7]
    return dict(passed=True,counts=count,near_band_controls=examples,surviving_profiles=profiles,
                scope='Exact integer/rational checks. No asymptotic graph realizations or numerical spectral classification claimed.')

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
