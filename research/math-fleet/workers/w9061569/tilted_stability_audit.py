import json
from fractions import Fraction as F
from itertools import product
import networkx as nx
import numpy as np

counts=dict(graphs=0,irregular=0,degree_ledgers=0,row_checks=0,contact_checks=0,
            bad_angle_checks=0,derivative_checks=0,quartic_checks=0,scalar_profiles=0,
            near_optimal_profiles=0,slack_profiles=0,projection_blocks=0,
            noncommuting_projection_blocks=0,near_threshold_blocks=0)
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    A=nx.to_numpy_array(G,dtype=np.int64); A2=A@A
    if np.any(A2-np.diag(np.diag(A2))>1): continue
    deg=A.sum(1); d=int(deg.min()); u=deg-d
    counts['graphs']+=1; counts['irregular']+=int(len(set(deg))>1)
    Q=np.ones_like(A)+d*np.eye(n,dtype=np.int64)-A2
    S=n+d-d*d
    for i in range(n):
        assert int((Q[i]*Q[i]).sum())==S-(d+1)*u[i]+u[i]**2-(A@u)[i]
        counts['row_checks']+=1
    for j in range(3):
        p=F(int((u>=j+1).sum()),n); x=F(int(u.sum()),n)-j
        low=F(sum(int(j-z) for z in u if z<=j),n)
        extra=F(sum(int(z-j-1) for z in u if z>=j+1),n)
        assert p-x==low-extra
        if extra==0: assert p-x>=F(int((u<j).sum()),n)
        counts['degree_ledgers']+=1
c=F(25,18); a=F(11,8); b=F(3,8); base=F(2591,12500); D=F(9,12500)
def gap(s): return a*s*s-b*s**4-max(0,c*s-c+1)
def H(p,x): return (2-c+2*c*x)*p-a*p*p+b*p**3*(2-p)
def deriv(p,x): return 2-c+2*c*x-2*a*p+b*(6*p*p-4*p**3)
for i in range(12001):
    s=F(i,12000); distance=min(s,abs(s-F(2,3)),1-s)
    assert gap(s)>=F(7,48)*distance**2
    counts['contact_checks']+=1
    if F(19,100)<=s<=F(37,100):
        assert gap(s)>=F(1,30)
        counts['bad_angle_checks']+=1
for i in range(501):
    x=F(i,1000); q=x+F(1,4); C=F(1,2)-2*x
    assert C+H(x,x)>=base+F(9,5)*(x-F(2,5)-F(1,1350))**2
    assert deriv(q,x)>=F(47,1152)
    counts['quartic_checks']+=1; counts['derivative_checks']+=1
    for j in range(101):
        p=x+(1-x)*F(j,100)
        if p<=q: assert H(p,x)>=H(x,x)+F(47,1152)*(p-x)
        if x>=F(19,50) and p<=F(11,25): assert deriv(p,x)>=F(9,20)
        E=max(C+H(p,x),C+(F(1,2)+x)*p)
        assert E>=base
        counts['scalar_profiles']+=1
        if E<=F(26,125):
            assert F(19,50)<=x<=F(421,1000) and 0<=p-x<=F(1,625)
            counts['near_optimal_profiles']+=1
for i,j,k in product(range(21),repeat=3):
    S=D*F(i,20); V=D*F(j,20); B=D*F(9,25)*F(k,20)
    if S+V+F(25,9)*B>D: continue
    assert B<=F(81,312500) and 30*S+8*V<=F(27,1250) and 48*S/7<=F(108,21875)
    counts['slack_profiles']+=1
# Canonical projection eigenblocks with arbitrary rational PSD contractions T.
# Off-diagonal entries give noncommuting controls, not graph realizations.
for i in range(101):
    s=F(i,100); ks=[1-s,1+s]; ws=[int(k<F(18,25)) for k in ks]
    for l,r,h in product(range(5),range(5),range(-4,5)):
        t1,t2,z=F(l,4),F(r,4),F(h,16)
        if z*z>min(t1*t2,(1-t1)*(1-t2)): continue
        es=[1-t if w else t for w,t in zip(ws,[t1,t2])]
        V=sum(abs(1-c*k)*e for k,e in zip(ks,es)); S=gap(s)
        norm=(t1-ws[0])**2+(t2-ws[1])**2+2*z*z
        defect=t1+t2-t1*t1-t2*t2-2*z*z
        assert norm<=sum(es) and defect<=sum(es)
        assert sum(es)<=8*V+30*S
        counts['projection_blocks']+=1
        counts['noncommuting_projection_blocks']+=int(z!=0 and ks[0]!=ks[1])
        counts['near_threshold_blocks']+=int(any(abs(1-c*k)<F(1,8) for k in ks))
print(json.dumps(counts,sort_keys=True,indent=2))
