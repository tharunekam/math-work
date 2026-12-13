"""Exact integer/rational tests of the even-trace fixed-offset proof.
Scalar profiles are not graph realizations. No floating-point spectra are used.
"""
from fractions import Fraction as F
import json
import networkx as nx
import numpy as np

C = dict(graphs=0, irregular=0, wide_surplus=0, nearest_band=0,
         row_checks=0, trace_checks=0, retained_edge_checks=0,
         negative_diagonal_edge_checks=0, exact_centered_norm_checks=0,
         matrix_quartics=0, quartic_diagonal_checks=0,
         actual_perron_ledgers=0, scalar_perron_ledgers=0,
         degree_penalties=0, strict_degree_penalties=0,
         mirror_checks=0, shifted_chord_checks=0, shifted_positive_checks=0,
         higher_offset_checks=0)

def tr(M): return int(np.trace(M))

def check(G):
    n = len(G)
    if not n: return
    A = nx.to_numpy_array(G, dtype=np.int64)
    A2 = A @ A
    deg = A.sum(1)
    I = np.eye(n, dtype=np.int64)
    J = np.ones_like(A)
    if (A2 - np.diag(deg)).max() > 1: return
    dmin = int(deg.min())
    if dmin == 0: return
    q = np.diag(A2 @ A)
    for d in sorted({dmin, max(1,dmin-2)}):
        u = deg-d; H = A @ u; S = n+d-d*d
        U = int(u.max()); us = int(u.sum()); u2 = int(u @ u)
        M = d*I-A2; Q = J+M; Q2 = Q @ Q; AQ = A @ Q
        L = Q - np.diag(1-u)
        assert np.all((L == 0) | (L == 1))
        assert np.array_equal(L.sum(1), S-1-(d-1)*u-H)
        assert np.array_equal(np.diag(Q2),S-(d+1)*u-H+u*u)
        assert np.array_equal(np.diag(AQ),deg-q)
        assert np.all(deg-q <= L.sum(1))
        assert tr(Q2)==n*S-(2*d+1)*us
        assert tr(AQ)==n*d+us-int(q.sum()) >= 0
        assert tr(A2@Q)==n*d+(1-d)*us-u2
        C['row_checks']+=4*n; C['trace_checks']+=3
        X=n*u-us
        assert int((A@X)@(A@X)) <= (d+U+S-2)*int(X@X)
        C['exact_centered_norm_checks']+=1
        edge=A.astype(bool)
        assert np.all(Q2[edge]>=((2-u[:,None]-u[None,:])*Q)[edge])
        C['retained_edge_checks']+=int(edge.sum())
        C['negative_diagonal_edge_checks']+=int((edge & ((u[:,None]>1)|(u[None,:]>1))).sum())
        assert tr(A@Q2)>=2*tr(AQ)-2*int(u@(deg-q))
        assert tr(A@Q2)==tr(A@M@M)+2*int((A@M).sum())+n*int(A.sum())
        C['trace_checks']+=2
        for t,s,B,D in ((0,-2,1,2),(0,-4,1,5),(0,-6,0,9),(2,4,0,3),(-1,4,2,-1),(1,-3,0,2)):
            k=t+s; ell=-(B+D+t*s); m=-(t*D+s*B); gamma=t*s*d+B*D
            P=(A2-t*A+(B-d)*I)@(A2-s*A+(D-d)*I)
            assert np.array_equal(P,M@M+k*A@M+ell*M+m*A+gamma*I)
            K2=2*Q2+k*(A@Q+Q@A)+2*ell*Q+2*m*A+2*gamma*I
            diff=2*(M@J+J@M+J@J)+k*(A@J+J@A)+2*ell*J
            assert np.array_equal(K2-2*P,diff)
            assert np.array_equal(np.diag(K2),2*(S-(d+1)*u-H+u*u+k*(deg-q)+ell*(1-u)+gamma))
            C['matrix_quartics']+=1; C['quartic_diagonal_checks']+=n
        C['graphs']+=1; C['irregular']+=int(deg.max()!=deg.min())
        C['wide_surplus']+=int(U>1)
        C['nearest_band']+=int(n in (d*d+d//2,d*d+d//2+1))

for G in nx.graph_atlas_g(): check(G)
check(nx.from_graph6_bytes(b'Iu?gqWcCg'))
for G in [nx.cycle_graph(i) for i in range(5,26)]+[nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph()]:check(G)
for m in range(2,9):
    G=nx.star_graph(m*m);check(G)
    n=len(G);d=1;A=nx.to_numpy_array(G,dtype=np.int64);I=np.eye(n,dtype=np.int64);J=np.ones_like(A)
    M=d*I-A@A;Q=J+M;z=np.ones(n,dtype=np.int64);z[0]=m
    den=2*m*m;Qscaled=den*M+n*np.outer(z,z)
    w=F((m-1)**2,2*n)
    delta=w*(2*m)
    deg=A.sum(1);v=F(int(deg@deg),n)-F(int(deg.sum()),n)**2
    assert v==w*(2*m)**2-delta**2
    assert F(tr(A@Q@Q)*den**2-tr(A@Qscaled@Qscaled),den**2)==n*w*(2*m)*(2*(m*m-m*m+m*m-d)-n)
    C['actual_perron_ledgers']+=1

for d in (10,100,1000,10000,10**6):
    for a in range(5):
        lam=F(d)+F(a,4);mu=F(-3,2);w=F(1,d*d+3);N=d*d+d//2
        delta=w*(lam-mu);v=w*(lam-mu)**2-delta**2
        lhs=2*N*w*(mu*(d-mu*mu)-lam*(d-lam*lam))+N*N*w*(mu-lam)
        rhs=N*w*(lam-mu)*(2*(lam*lam+lam*mu+mu*mu-d)-N)
        assert lhs==rhs and v>=0
        C['scalar_perron_ledgers']+=1
for j in range(11):
    sigma=F(4*j+3,2);U=2*j+1
    for k in range(21):
        delta=F(k,20);alpha=F(2*j+1,2)+delta
        for u in range(U+1):
            for h in (0,1,2):
                e=sigma-u-alpha-F(h,10)
                left=delta*delta*(u-j);right=(j+1)*e*e
                assert left<=right
                C['degree_penalties']+=1;C['strict_degree_penalties']+=int(left<right)
    for t in range(1,7):
        for T in range(t+1,17):
            for p in [F(i,40) for i in range(41)]:
                if t*t+(T*T-t*t)*p<=sigma:
                    assert t-(t+T)*p >= (t*T-sigma)/(T-t)
                    C['mirror_checks']+=1
    for T in range(2,81,2):
        for ell in (0,1,2,5):
            for i in range(41):
                alpha=F(2*j+1,2)*F(i,40);tau=sigma-2*alpha
                v=alpha*(U-alpha) # extremal bounded-variance profile; j=0 is exact
                B=ell;D=F(T*T,4)+ell
                bbar=tau/T;w=(alpha*tau-v)/T
                gap=(2-B-D)*bbar-2*w-T*(1-alpha)+T*B-(tau*tau-T*tau+v)
                assert gap==T*(sigma-alpha-1+B)-tau*tau+(2-B-D-2*alpha)*tau/T+(F(2,T)-1)*v
                assert gap==T*(3*sigma/4-alpha/2-1+ell)-tau*tau+(2-2*ell-2*alpha)*tau/T+(F(2,T)-1)*v
                if j==0:
                    base=(1-2*alpha)*F(9*(T-2),8)+2*alpha*F(7*T-4,8)+(3-F(2,T))*alpha*(F(1,2)-alpha)
                    assert gap==base+(ell-1)*(T-2*tau/T)
                    C['shifted_chord_checks']+=1
                    if ell>=1:
                        lower=min(F(9*(T-2),8),F(7*T-4,8))+(ell-1)*(T-F(3,T))
                        assert gap>=lower
                        if ell>=2 or T>=4:
                            assert lower>0;C['shifted_positive_checks']+=1
                if ell>=1 and T>=8*(j+1):
                    assert gap>=3*j*j+F(15*j,2)+F(17,4)>0
                    C['higher_offset_checks']+=1
print(json.dumps(C,indent=2,sort_keys=True))
