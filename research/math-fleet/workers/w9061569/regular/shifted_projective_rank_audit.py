#!/usr/bin/env python3
"""Exact graph/rank audit, no floating point. Run without Python -O."""
import itertools, json, math
import numpy as np
import networkx as nx
from sympy import Matrix, isprime
from sympy.polys.matrices import DomainMatrix


def rank_mod(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p
    r=0
    for j in range(M.shape[1]):
        ix=np.flatnonzero(M[r:,j])
        if not len(ix):continue
        i=r+int(ix[0]); M[[r,i]]=M[[i,r]]
        M[r]=(M[r]*pow(int(M[r,j]),-1,p))%p
        M[r+1:]=(M[r+1:]-M[r+1:,j,None]*M[r])%p
        r+=1
        if r==M.shape[0]:break
    return r


def rank_Q(M):
    return DomainMatrix.from_Matrix(Matrix(M.tolist())).rank()


def polarity(q):
    pts=[(1,y,z) for y in range(q) for z in range(q)]+[(0,1,z) for z in range(q)]+[(0,0,1)]
    P=np.array(pts,dtype=np.int64); x,y,z=P.T
    C=((x[:,None]*z+z[:,None]*x-2*y[:,None]*y)%q==0).astype(np.int64)
    assert np.trace(C)==q+1 and np.all(C.sum(1)==q+1)
    assert np.array_equal(C@C,q*np.eye(len(C),dtype=np.int64)+1)
    return C,pts


def inequalities(D,b,e,k,Lambda,r):
    M0=max(0,b-2*(r+1)-3*e)
    E=4*k*(k-1)+4*(D+1)*e+2*b+(r+1)**2
    return (D*k-e)**2 <= (r+1)*(Lambda+1)*b*k, M0*M0<=8*r*E, max(0,b-3*e)**2<=8*r*(b+D)*k


def check(A,label):
    n=len(A); g=A.sum(1); D=int(max(g)); d=int(min(g)); assert D>=3 and n==D*(D-1)
    assert np.array_equal(A,A.T) and not np.diag(A).any()
    B=A@A; assert np.max(B-np.diag(g))<=1
    L=1+np.diag(g-1)-B; ell=L.sum(1); Lambda=int(max(ell))
    f=D-g; t=np.flatnonzero(f); h=np.flatnonzero(f==0); b=len(t); ev=f-(f>0); e=int(sum(ev)); k=b-D+1
    assert np.array_equal(ell,(D-1)*f-1+A@f)
    x=(A[:,t].sum(1))[t]; y=(A[:,t].sum(1))[h]-1; z=(A@ev)[h]
    ET=int(sum((A@ev)[t])); EH=int(sum(z)); assert np.min(y,initial=0)>=0
    assert int(sum(x)+sum(y))==D*k-e
    C=B[np.ix_(t,t)]-np.diag(g[t]); mC=int(C.sum())//2
    mH=int(L[np.ix_(h,h)].sum())//2
    assert 2*mC==int(sum(x*(x-1))+sum(y*(y+1)))
    assert int(sum(x*x)+sum(y*y))+2*mH==b*k-(D-1)*e-ET+EH<=b*k
    # Extension bound is checked explicitly on small controls, and follows
    # from Furedi on q>=14. Some small graphs need not satisfy the hypothesis.
    if D<15:
        G=nx.from_numpy_array(C); alpha=nx.algorithms.clique.graph_clique_number(nx.complement(G)) if hasattr(nx.algorithms.clique,'graph_clique_number') else max(map(len,nx.find_cliques(nx.complement(G))),default=0)
        if 2*alpha>b+e:return None
    else:alpha=None
    assert k>=1 and D*k>=e
    R={int(np.flatnonzero(L[j])[0]) for j in h if ell[j]==1 and f[int(np.flatnonzero(L[j])[0])]>0}
    U=[i for i in t if i not in R]; cU=int(L[np.ix_(U,h)].sum()); c=int(L[np.ix_(t,h)].sum())
    assert cU<=k*(k-1)+e+2*D*e
    assert c==-k*(k-1)+(D-2)*e+ET+int(sum(x*(x-1))+sum(y*y))
    assert c>=D*k-k*(k-1)+(D-3)*e+ET+int(sum(x*x-2*x))
    mU=int(B[np.ix_(U,U)].sum()-sum(g[U]))//2
    assert 2*mU<=4*k*(k-1)+4*(D+1)*e+2*b+len(R)**2
    U1=[i for i in U if ev[i]==0]; C1=B[np.ix_(U1,U1)]-np.diag(g[U1]); G1=nx.from_numpy_array(C1)
    matching=sorted(tuple(sorted(edge)) for edge in nx.maximal_matching(G1)); m=len(matching)
    assert 4*m>=b-2*len(R)-3*e
    # Verify an explicit induced matching certificate using deterministic greedy
    # minimum-degree independent-set extraction. The size may differ from the
    # Caro-Wei bound, so only the verified rank lower is used here.
    conflict=nx.Graph();conflict.add_nodes_from(range(m))
    for i,j in itertools.combinations(range(m),2):
        if any(G1.has_edge(u,v) for u in matching[i] for v in matching[j]):conflict.add_edge(i,j)
    assert conflict.number_of_edges()<=mU-m
    pick=[]
    while conflict:
        v=min(conflict,key=lambda v:(conflict.degree(v),v));pick.append(v);conflict.remove_nodes_from([v,*list(conflict[v])])
    endpoints=[U1[u] for v in pick for u in matching[v]]
    if endpoints:
        assert np.array_equal(B[np.ix_(endpoints,endpoints)]-(D-1)*np.eye(len(endpoints),dtype=np.int64),np.kron(np.eye(len(pick),dtype=np.int64),[[0,1],[1,0]]))
    M=B-(D-1)*np.eye(n,dtype=np.int64)
    ranks={str(p):rank_mod(M,p) for p in [2,3,5,7,11,101]}
    if n<=110:ranks['Q']=rank_Q(M)
    for r in ranks.values():
        assert len(R)<=r+1 and 2*len(pick)<=r
        assert all(inequalities(D,b,e,k,Lambda,r)),(label,D,b,e,k,Lambda,r)
    return dict(label=label,N=n,D=D,d=d,b=b,e=e,k=k,Lambda=Lambda,alpha_small=alpha,R=len(R),mC=mC,mU=mU,ranks=ranks,positive_part_checks=sum(b-2*(r+1)-3*e>0 for r in ranks.values()),full_matching_checks=sum(b>3*e for r in ranks.values()))


def actual_control(q,h):
    P,pts=polarity(q); A=P-np.diag(np.diag(P)); v=next(i for i in range(len(A)) if P[i,i]==0 and sum(P[i]*np.diag(P))==2)
    A=np.delete(np.delete(A,v,axis=0),v,axis=1); D=q+1
    g=A.sum(1); center=int(np.flatnonzero(g==D-2)[0])
    # A genuine C4-free graph of minimum degree D-h, with bounded e.
    for w in [int(j) for j in np.flatnonzero(A[center]) if g[j]==D][:max(0,h-2)]:A[center,w]=A[w,center]=0
    assert min(A.sum(1))==D-h
    return check(A,f'polarity q={q}, h={h}')


def params(q,h):
    D=q+1;m=(math.isqrt(D-1)+4)//4; b=D+2*m+h+1;k=b-D+1;e=h-1;d=D-h;n=D*(D-1);r=4*m+6;K=n-2-d*(d-2)
    # All previous nonsquare trace-rank inequalities, by exact rank at q
    # and the low-rank-perturbation bound at all other q'.
    assert d*d<=(r-1)**2*K and d*d<=(n-r-1)**2*K
    assert n-r>=0 and (n-r)%2==0 and (d+h-1)**2<=n-d
    lhs=max(0,b-2*(r+1)-3*e)**2; rhs=8*r*(4*k*(k-1)+4*(D+1)*e+2*b+(r+1)**2)
    return dict(q=q,h=h,N=n,d=d,m=m,b=b,e=e,k=k,rank_exact_symbolic=r,K=K,lhs=lhs,rhs=rhs,excluded=lhs>rhs)


def materialized(q,h):
    row=params(q,h); P,pts=polarity(q); v=pts.index((0,1,0)); assert P[v,v]==0
    w=np.delete(P[v],v); C0=np.delete(np.delete(P,v,axis=0),v,axis=1); C=C0.copy(); n=len(C); assert np.array_equal(C0@C0,q*np.eye(n,dtype=np.int64)+1-np.outer(w,w))
    available=set(np.flatnonzero((w==0)&(np.diag(C0)==0)).tolist()); center=min(available);available.remove(center)
    leaves=sorted(i for i in available if C[center,i])[:h]; assert len(leaves)==h
    for j in leaves:C[center,j]=C[j,center]=0;available.remove(j)
    for _ in range(row['m']):
        i=min(available);available.remove(i);j=min(j for j in available if C[i,j]);available.remove(j);C[i,j]=C[j,i]=0
    B=C@C;g=C.sum(1); assert min(g)==row['d'] and sum(g)%2==0
    assert np.array_equal(np.diag(B),g) and np.max(B-np.diag(g))<=1
    f=q+1-g;assert np.count_nonzero(f)==row['b'] and sum(f-(f>0))==row['e']
    r=rank_Q(B-q*np.eye(n,dtype=np.int64));assert r==row['rank_exact_symbolic']
    # A nonzero modular determinant certifies rational nonsingularity.
    assert any(rank_mod(C,p)==n for p in [101,103,107])
    B=B.astype(object);g=g.astype(object);v0=np.ones(n,dtype=object);u=g.copy()
    for j in range(5):
        v1=B@v0;assert g@u==sum(v1);v0=v1;u=B@u
    row['materialized']=True;row['rank_exact_replayed']=r
    return row


def main():
    # All labelled 6-vertex C4-free graphs with max degree 3: N=D(D-1).
    census=eligible=rankchecks=0; small=[]
    pairs=list(itertools.combinations(range(6),2))
    for bits in range(1<<len(pairs)):
        A=np.zeros((6,6),dtype=np.int64)
        for j,(u,v) in enumerate(pairs):
            if bits>>j&1:A[u,v]=A[v,u]=1
        B=A@A
        if max(A.sum(1))!=3 or np.max(B-np.diag(np.diag(B)))>1:continue
        census+=1; result=check(A,'labelled n=6')
        if result is not None:eligible+=1;rankchecks+=len(result['ranks']);small.append(result)
    controls=[]
    for q,h in [(3,2),(5,2),(5,3),(7,2),(17,2),(17,3),(19,4)]:
        result=actual_control(q,h)
        if result is not None:controls.append(result)
    for label,record in [('G16 n=12',':K`?KGBbKlArLGyIFcXV'),('G16 n=30',':]__@_bbC`CaD`EdFG_BeFIiJaCKgHKLbGfJNaLN_MOcEQhIPR`DKdPQTkNRT`OSTeJPUaFRVbMWXYcLOW_HVX[')]:
        A=nx.to_numpy_array(nx.from_sparse6_bytes(record.encode()),dtype=np.int64);result=check(A,label);assert result;controls.append(result)
    candidates=[materialized(q,h) for q,h in [(11,2),(13,3),(17,2)]]
    for h in range(2,9):
        q=10001
        while True:
            if isprime(q) and params(q,h)['excluded']:
                candidates.append(params(q,h));break
            q=2*q+1
            while not isprime(q):q+=2
    print(json.dumps(dict(labelled_n6_max3_c4free=census,extension_eligible=eligible,small_rank_checks=rankchecks,small_positive_part_checks=sum(z['positive_part_checks'] for z in small),small_full_matching_checks=sum(z['full_matching_checks'] for z in small),actual_controls=controls,candidates=candidates),indent=2))

if __name__=='__main__':main()
