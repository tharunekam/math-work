import json
from fractions import Fraction as F
from itertools import product
import networkx as nx
import numpy as np

counts=dict(graphs=0,irregular=0,induced_fourth=0,hinge_contacts=0,hinge_checks=0,
            parametric_hinge_checks=0,projection_ledgers=0,large_projection_ledgers=0,
            derivative_checks=0,endpoint_checks=0,scalar_checks=0,interpolation_checks=0)
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    A=nx.to_numpy_array(G,dtype=np.int64); M=A@A
    if np.any(M-np.diag(np.diag(M))>1): continue
    counts['graphs']+=1; counts['irregular']+=int(len(set(A.sum(1)))>1)
    for mask in range(1,1<<n):
        H=[i for i in range(n) if mask>>i&1]; X=A[np.ix_(H,H)]; r=X.sum(1); XX=X@X
        assert np.sum(XX*XX)==2*np.sum(r*r)-np.sum(r)
        counts['induced_fourth']+=1
c=F(25,18); a=F(11,8); b=F(3,8)
for i in range(12001):
    s=F(i,12000); q=a*s*s-b*s**4; hinge=max(0,c*s-c+1)
    assert q-hinge>=0
    assert q-(c*s-c+1)==(1-s)*(3*s-2)**2*(3*s+7)/72
    counts['hinge_checks']+=1; counts['hinge_contacts']+=int(q==hinge)
for i in range(1,61):
    v=F(i,60); cv=2*(v+1)**2/(3*v+2); av=(3*v*v+2*v+1)/(v*(3*v+2))
    for j in range(121):
        s=F(j,120); q=av*s*s+(1-av)*s**4
        assert q-(cv*s-cv+1)==(1-s)*(s-v)**2*(s+2*v+1)/(v*(3*v+2))
        assert q>=max(0,cv*s-cv+1)
        counts['parametric_hinge_checks']+=1
# Exact spectra of canonical two-projection blocks, including intersection and common kernel.
for m in range(1,6):
    for sv in product([F(0),F(1,3),F(2,3),F(1)],repeat=m):
        k=sum(s==1 for s in sv)
        for extra in [0,1,3]:
            n=2*m-k+extra
            eig=[F(0)]*extra+[F(2)]*k
            for s in sv:
                if s!=1: eig.extend([1-s,1+s])
            assert len(eig)==n
            assert sum(max(0,1-c*v) for v in eig)==n-2*m+sum(max(0,c*s-c+1) for s in sv)
            counts['projection_ledgers']+=1; counts['large_projection_ledgers']+=int(2*m>n)

def H(p,x,g): return (2*g-c+2*c*x)*p-a*g*p*p+b*g*p**3*(2-p)
def D(p,x,g): return 2*g-c+2*c*x-2*a*g*p+b*g*(6*p*p-4*p**3)
def C(x,g): return F(3,2)-g-2*x
def L(x,p,g): return C(x,g)+(g-F(1,2)+x)*p
G=F(143,100); l=F(207,1000); u=F(1,400)
for i in range(301):
    x=F(i,600); q=x+F(1,4)
    for g,target in [(F(1),l),(G,u)]:
        assert D(q,x,g)==183*g/128-c+(2*c-61*g/32)*x+g*x*x*(F(9,8)-3*x/2)
        assert D(q,x,g)>=0
        counts['derivative_checks']+=1
        assert C(x,g)+H(x,x,g)>=target and L(x,q,g)>=target
        counts['endpoint_checks']+=1
        for j in range(101):
            p=x+(1-x)*F(j,100)
            if p<=q: assert D(p,x,g)>=D(q,x,g)>=0 and H(p,x,g)>=H(x,x,g)
            assert max(C(x,g)+H(p,x,g),L(x,p,g))>=target
            counts['scalar_checks']+=1
    for j in range(21):
        g=1+(G-1)*F(j,20); target=(l*(G-g)+u*(g-1))/(G-1)
        assert C(x,g)+H(x,x,g)>=target and L(x,q,g)>=target
        counts['interpolation_checks']+=1
x=p=F(2,5)
assert C(x,F(1))+H(p,x,F(1))==F(9328,45000)>F(41,200)
assert F(21,100)>=C(x,F(1))+H(p,x,F(1))
print(json.dumps(counts,sort_keys=True,indent=2))
