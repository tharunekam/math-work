"""Exact graph and rational scalar audit; scalar controls are not graph constructions."""
from fractions import Fraction as F
import json, itertools
import networkx as nx
import numpy as np

C = dict(graphs=0, irregular=0, cross_checks=0, strict_cross=0,
         row_checks=0, centered_norm_checks=0, nearest_band=0,
         fixed_offset_band_checks=0, finite_threshold_controls=0,
         chord_checks=0, limiting_profiles=0, equality_profiles=0,
         spectral_window_checks=0, enlarged_window_checks=0,
         polynomial_checks=0)

def trace(a): return int(np.trace(a))

def check(G):
    n = len(G)
    if n == 0: return
    A = nx.to_numpy_array(G, dtype=np.int64)
    deg = A.sum(1); A2=A@A
    if int(deg.min()) < 1 or (A2-np.diag(deg)).max() > 1: return
    d=int(deg.min()); u=deg-d; S=n+d-d*d; us=int(u.sum())
    I=np.eye(n,dtype=np.int64); Q=np.ones_like(A)+d*I-A2
    L=Q-np.diag(1-u); ell=L.sum(1); q=np.diag(A2@A); b=deg-q
    assert np.all((L==0)|(L==1)) and np.all(b<=ell)
    assert np.array_equal(ell,S-1-(d-1)*u-A@u)
    assert trace(Q@Q)==n*S-(2*d+1)*us
    assert trace(A@Q)==n*d+us-int(q.sum())
    C['graphs']+=1; C['irregular']+=int(deg.min()!=deg.max()); C['row_checks']+=3*n
    marks=[u>0,u>=2,np.arange(n)%2==0,np.arange(n)%3==0]
    if n<=7: marks.extend(np.array([(m>>i)&1 for i in range(n)],dtype=bool) for m in range(1<<n))
    for h in marks:
        cross=int(A[np.ix_(h,~h)].sum()); high=int(q[h].sum()); low=int(q[~h].sum())
        cap=low+int(b[h].sum()); assert cross<=cap
        C['cross_checks']+=1; C['strict_cross']+=int(cross<cap)
        z=n*h.astype(np.int64)-int(h.sum()); az=A@z
        if d>=2:
            assert int(az@az)<=(d+S)*int(z@z)
            C['centered_norm_checks']+=1
    for j in range(4):
        if n not in ((d+j)**2+(d+j)//2,(d+j)**2+(d+j)//2+1): continue
        U=2*j+1; M=2*j+4; K=U*M; cc=(j+1)**2
        F0=2*K+M; G0=3*cc+6*U+(16*U*(1+U)*K*K if j else 0)
        val=F(trace(Q@Q)-trace(A@Q),n*d)
        deficit=F(1,4)-F(G0,d)-val
        assert deficit<=0 or deficit*deficit<=F(F0*F0,d)
        C['fixed_offset_band_checks']+=1; C['nearest_band']+=int(j==0)
        C['finite_threshold_controls']+=int(d>=4*(cc+U+F(4*j+3,2)+2))

for G in nx.graph_atlas_g(): check(G)
check(nx.from_graph6_bytes(b'Iu?gqWcCg'))
for G in [nx.cycle_graph(k) for k in range(5,26)]+[nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph(),nx.hoffman_singleton_graph()]: check(G)
for d in range(2,11): check(nx.star_graph(d*d))

for i in range(41):
    x=F(i,20)
    for k in range(21):
        p=F(k,20); err=max(F(0),x-p)
        assert p*(1+2*x-p)>=x*(1+x)-err*(1+x)
        C['chord_checks']+=1
        if x<=F(1,2) and p>=x:
            high=p*(F(1,2)+x); rho=max(high,2*high-p*p)
            if rho>1: continue
            gap=F(1,2)-2*x+rho
            assert gap>=F(1,4)
            if gap==F(1,4):
                assert (x,p,rho)==(F(1,2),F(1,2),F(3,4))
                C['equality_profiles']+=1
            C['limiting_profiles']+=1
for d in range(1,101):
    for i in range(-150,151):
        mu=F(i,10); g=d-mu*mu; D=g*g-mu*g
        good=(mu>0 and 0<=g<=mu) or (mu<0 and mu<=g<=0)
        assert (D<=0)==good
        C['spectral_window_checks']+=1
for i in range(-120,21):
    t=F(i,100); assert t*t+t<=F(6,25)
    C['enlarged_window_checks']+=1
    for B,mu in itertools.product(range(-3,4),[F(-9,2),F(-1),F(0),F(3,2),F(8)]):
        g=B-t*mu
        assert g*g-mu*g==(t*t+t)*mu*mu-(2*t+1)*B*mu+B*B
        C['polynomial_checks']+=1
print(json.dumps(C,sort_keys=True,indent=2))
