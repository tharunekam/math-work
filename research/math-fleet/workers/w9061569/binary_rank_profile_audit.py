"""Exact GF(2) quotient and rank-profile certificates, W9061569 G23.
Dependencies: numpy, networkx. No numerical eigenvalue or determinant approximations.
"""
import json
import numpy as np
import networkx as nx
from itertools import combinations

F = np.uint8
POLYS = [(0,1),(1,1),(1,1,1),(1,1,0,1),(1,0,1,1)]


def rref(a):
    a=np.array(a,dtype=F,copy=True)%2
    n,m=a.shape;p=[]
    for j in range(m):
        r=len(p)
        if r==n:break
        ix=np.flatnonzero(a[r:,j])
        if not len(ix):continue
        i=r+int(ix[0]);a[[r,i]]=a[[i,r]]
        ix=np.flatnonzero(a[:,j]);ix=ix[ix!=r];a[ix]^=a[r]
        p.append(j)
    return a,p


def rank(a): return len(rref(a)[1])

def basis(a): return a[:,rref(a)[1]]

def kernel(a):
    rr,p=rref(a);m=a.shape[1];free=[j for j in range(m) if j not in p]
    k=np.zeros((m,len(free)),dtype=F)
    for z,j in enumerate(free):
        k[j,z]=1;k[p,z]=rr[:len(p),j]
    assert not (a@k%2).any()
    return k


def quotient(P,d):
    n=len(P);W=basis(np.column_stack((np.ones(n,dtype=F),d)))
    while True:
        Z=basis(np.column_stack((W,P@W%2)))
        if Z.shape[1]==W.shape[1]:break
        W=Z
    V=kernel(W.T)
    R=W@kernel(W.T@W%2)%2
    assert rank(np.column_stack((V,R)))==V.shape[1]
    assert rank(np.column_stack((R,P@R%2)))==R.shape[1]
    assert rank(np.column_stack((V,P@V%2)))==V.shape[1]
    q=V.shape[1]-R.shape[1]
    assert q%2==0
    return V,R,W.shape[1]


def evaluate(P,f):
    n=len(P);eye=np.eye(n,dtype=F);M=np.zeros_like(P)
    for c in reversed(f):M=(M@P+c*eye)%2
    return M


def profile(T,V=None,R=None):
    n=len(T)
    if V is None:V=np.eye(n,dtype=F);R=np.zeros((n,0),dtype=F)
    Z=V.copy();r=[V.shape[1]-R.shape[1]]
    for j in range(n+1):
        Z=T@Z%2;s=rank(np.column_stack((Z,R)))-R.shape[1];r.append(s)
        if s==r[-2]:return r
    raise AssertionError('rank failed to stabilize')


def drops(rs):return [a-b for a,b in zip(rs,rs[1:])]

def compatible(rs,e):
    b=drops(rs)
    return all(x%(2*e)==0 for x in b) and all(a>=b and not(a==b and a%(4*e)==2*e) for a,b in zip(b,b[1:]))


def codegrees(B):
    P=B.astype(np.int64).T@B.astype(np.int64)
    Q=P.copy();np.fill_diagonal(Q,0)
    assert Q.max(initial=0)<=1
    return P


def detmod(B,p=65521):
    A=B.astype(np.int64).copy();det=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i,j]),None)
        if i is None:return 0
        if i!=j:A[[j,i]]=A[[i,j]];det=-det
        t=int(A[j,j]);det=det*t%p
        A[j]=A[j]*pow(t,-1,p)%p
        A[j+1:]=(A[j+1:]-A[j+1:,j,None]*A[j])%p
    return det%p


def affine(k,b):
    pts=[(x,y) for x in range(k) for y in range(b)]
    return np.array([[int((y+t-x*s)%b==0) for s,t in pts] for x,y in pts],dtype=F)


def gf_mul(a,b,mod):
    out=0;top=1<<(mod.bit_length()-1)
    while b:
        if b&1:out^=a
        b>>=1;a<<=1
        if a&top:a^=mod
    return out


def even_field_graph(k,q,mod):
    pts=[(x,y) for x in range(1,k+1) for y in range(q)]
    return np.array([[int(y^t==gf_mul(x,s,mod)) for s,t in pts] for x,y in pts],dtype=F)


CASES=[
 (4,7,[(24,16,27,5),(26,4,15,24),(17,22,4,9),(14,11,9,19)]),
 (4,11,[(14,32,20,27),(33,27,14,34),(1,23,43,25),(29,13,43,22),(18,41,40,31),(36,14,39,27),(28,5,31,28),(26,6,7,38),(29,40,17,32),(25,14,23,33),(10,40,1,4)]),
 (4,13,[(5,30,47,26),(33,29,6,27),(24,50,30,50)]),
 (6,11,[(21,7,13,26),(1,25,43,62)]),
 (6,13,[(71,26,25,60),(5,77,8,65),(41,65,11,41),(44,72,75,47),(44,20,8,48),(62,21,41,47)]),
 (6,17,[(21,35,68,75)])]


def run():
    stats=dict(graph_controls=0,irregular_controls=0,mixed_parity_controls=0,all_even_controls=0,polynomial_profiles=0,nontrivial_profiles=0,positive_plateaus=0,power_square_checks=0,nontrivial_radicals=0,quotient_repair_controls=0,split_checks=0)
    repair=None
    def graph(A,label):
        nonlocal repair
        assert np.array_equal(A,A.T) and not np.diag(A).any()
        P=codegrees(A)%2;P=P.astype(F);degree=A.sum(0);d=(degree%2).astype(F)
        V,R,w=quotient(P,d)
        stats['graph_controls']+=1
        stats['irregular_controls']+=int(len(set(degree))>1)
        stats['mixed_parity_controls']+=int(len(set(d))>1)
        stats['all_even_controls']+=int(not d.any())
        stats['nontrivial_radicals']+=int(R.shape[1]>0)
        # Actual A preserves both spaces, and induces the square root.
        assert rank(np.column_stack((R,A@R%2)))==R.shape[1]
        assert rank(np.column_stack((V,A@V%2)))==V.shape[1]
        for f in POLYS:
            T=evaluate(A,f);S=evaluate(P,f);e=len(f)-1
            assert np.array_equal(T@T%2,S)
            rs=profile(S,V,R);root=profile(T,V,R)
            assert all(r%2==0 for r in root)
            assert compatible(rs,e)
            assert all(r==root[min(2*i,len(root)-1)] for i,r in enumerate(rs))
            stats['power_square_checks']+=len(rs)
            stats['polynomial_profiles']+=1
            stats['nontrivial_profiles']+=int(len(rs)>2)
            stats['positive_plateaus']+=sum(a==b and a>0 for a,b in zip(drops(rs),drops(rs)[1:]))
        full=profile(P^np.eye(len(P),dtype=F))
        if not compatible(full,1):
            stats['quotient_repair_controls']+=1
            if repair is None:repair={'label':label,'order':len(A),'edges':np.argwhere(np.triu(A,1)).tolist(),'degree':degree.tolist(),'full':full,'quotient':profile(P^np.eye(len(P),dtype=F),V,R)}
    for i,G in enumerate(nx.graph_atlas_g()):
        if not len(G):continue
        A=nx.to_numpy_array(G,dtype=F)
        C=A.astype(np.int64)@A.astype(np.int64);np.fill_diagonal(C,0)
        if C.max(initial=0)<=1:graph(A,f'atlas-{i}')
    for k,q,mod in [(2,4,7),(4,8,11),(6,8,11),(8,16,19)]:graph(even_field_graph(k,q,mod),f'GF({q}),k={k}')
    for n in range(5,25):graph(nx.to_numpy_array(nx.cycle_graph(n),dtype=F),f'cycle-{n}')
    negative=[];saved=None
    for k,b,ss in CASES:
        B=affine(k,b)
        for i,j,a,d in ss:
            assert (B[i,a],B[j,d],B[i,d],B[j,a])==(1,1,0,0)
            B[i,a]=B[j,d]=0;B[i,d]=B[j,a]=1
            codegrees(B);codegrees(B.T)
        assert (B.sum(0)==k).all() and (B.sum(1)==k).all()
        P=codegrees(B);n=len(B);P2=P.astype(F)%2
        V,R,w=quotient(P2,np.zeros(n,dtype=F))
        rs=profile(P2^np.eye(n,dtype=F));rq=profile(P2^np.eye(n,dtype=F),V,R)
        assert drops(rs)==drops(rq) and not compatible(rq,1)
        offsets=[c for c in range(100) if (k+c+1)**2<=n<(k+c+3)**2]
        assert offsets
        dm=detmod(B)
        negative.append(dict(k=k,b=b,order=n,offsets=offsets,switches=ss,det_mod_65521=dm,rank_profile=rs,quotient_profile=rq,leave_degree=n-1-k*(k-1)))
        if k==4 and b==11:saved=B
    # A mixed-degree prescribed Gram candidate (not a minimum-degree witness).
    B=np.zeros((len(saved)+2,len(saved)+2),dtype=F);B[:-2,:-2]=saved;B[-2,-1]=B[-1,-2]=1
    P=codegrees(B).astype(F)%2;d=(B.sum(0)%2).astype(F);V,R,w=quotient(P,d)
    mixed=profile(P^np.eye(len(P),dtype=F),V,R);assert not compatible(mixed,1)
    for r in range(0,402,2):
        a=2*((r+2)//4);b=2*(r//4);assert a+b==r and a>=b
        for s in range(0,r+1,2):
            assert (b>=2*((s+2)//4))==(r>s or r%4==0)
            stats['split_checks']+=1
    assert repair is not None and stats['positive_plateaus']>0
    return dict(**stats,negative_candidates=negative,mixed_candidate=dict(order=len(P),degree_histogram={'4':len(saved),'1':2},quotient_rank_profile=mixed,det_mod_65521=detmod(B)),actual_mixed_control=repair,passed=True)


if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
