import itertools as it, json
import networkx as nx
import numpy as np
import sympy as sp

def gram(A):
    A=np.asarray(A,dtype=np.int64)
    B=A@A
    g=A.sum(axis=1)
    assert (A==A.T).all() and ((A==0)|(A==1)).all()
    assert (B.diagonal()==g).all()
    off=B.copy(); np.fill_diagonal(off,0)
    assert off.max(initial=0)<=1
    return B,g

def eligible(A,S):
    z=A[:,S].sum(axis=1); n=len(A); t=int(z.sum())
    if t%n or not ((t//n)*len(S))%2: return None
    a=t//n; z=z-a
    return (a,z) if int(z@z)==2 else None

def check(A,sets):
    n=len(A); ez=[eligible(A,S) for S in sets]; assert all(x is not None for x in ez)
    assert len(set().union(*map(set,sets)))==sum(map(len,sets))
    assert all(len(sets[i])*ez[j][0]==len(sets[j])*ez[i][0] for i,j in it.combinations(range(len(sets)),2))
    E=np.column_stack([x[1] for x in ez]); K=E.T@E
    for i,j,k in it.permutations(range(len(sets)),3):
        if K[i,j] and K[j,k]:
            assert abs(K[i,j])==abs(K[j,k])==abs(K[i,k])==1
            assert K[i,j]*K[j,k]*K[i,k]==1
    if not E.sum(axis=1).any():
        assert all(list(row).count(-2)==1 and np.count_nonzero(row)==2 for row in K)
    return K

def affine(q,short=False):
    P=[(x,y) for x in range(5) for y in range(q) if not(short and (x,y)==(0,0))]
    idx={p:i for i,p in enumerate(P)}
    A=np.array([[(y+v-x*u)%q==0 for u,v in P] for x,y in P],dtype=np.int64)
    sets=[[idx[x,y] for y in range(q) if (x,y) in idx] for x in range(5)]
    return A,idx,sets

def rounding(n,t):
    if not n: return 0 if not t else 10**20
    a,b=divmod(t,n); return n*a*a+(2*a+1)*b

def two_side_bound(n,s,t):
    return min((rounding(s,u)+rounding(n-s,t-u) for u in range(0,min(t,s*(s-1))+1,2) if 0<=t-u<=s*(n-s)),default=10**20)

def run():
    counts=dict(atlas_graphs=0,eligible_subsets=0,disjoint_balanced_pairs=0,disjoint_balanced_triples=0,nonzero_pair_moments=0,opposite_root_pairs=0)
    examples=[]
    for G in nx.graph_atlas_g():
        n=len(G)
        if n<2: continue
        A=nx.to_numpy_array(G,dtype=np.int64); B=A@A; np.fill_diagonal(B,0)
        if B.max()>1: continue
        counts['atlas_graphs']+=1
        subs=[]
        for s in range(1,n):
            for S in it.combinations(range(n),s):
                z=eligible(A,list(S))
                if z is not None: subs.append((set(S),z[0])); counts['eligible_subsets']+=1
        for r in [2,3]:
            for sel in it.combinations(subs,r):
                sets=[sorted(S) for S,a in sel]
                if len(set().union(*map(set,sets)))!=sum(map(len,sets)): continue
                if any(len(sel[i][0])*sel[j][1]!=len(sel[j][0])*sel[i][1] for i,j in it.combinations(range(r),2)): continue
                K=check(A,sets); counts['disjoint_balanced_'+('pairs' if r==2 else 'triples')]+=1
                if r==2 and K[0,1]:
                    counts['nonzero_pair_moments']+=1
                    if K[0,1]==-2: counts['opposite_root_pairs']+=1
                    if len(examples)<4: examples.append(dict(edges=list(G.edges()),sets=sets,gram=K.tolist()))
    A,idx,sets=affine(17); np.fill_diagonal(A,0)
    for i,v in enumerate([6,5,11,16],1):
        a,b=idx[0,0],idx[i,v]; assert not A[a,b]; A[a,b]=A[b,a]=1
    B,g=gram(A); K=check(A,sets[1:]); assert (K==np.eye(4,dtype=int)+1).all()
    control=dict(order=len(A),min_degree=int(g.min()),max_degree=int(g.max()),gram=K.tolist())
    C,idx,sets=affine(11,True); ys=[9,4,3,10]
    for j in range(4):
        a,b,c=idx[0,ys[j]],idx[0,ys[(j+1)%4]],idx[j+1,(-ys[j])%11]
        assert C[a,c] and not C[b,c]; C[a,c]=C[c,a]=0; C[b,c]=C[c,b]=1
    B,g=gram(C); E=np.column_stack([eligible(C,S)[1] for S in sets[1:]]); K=E.T@E
    assert K.tolist()==[[2,-1,0,-1],[-1,2,-1,0],[0,-1,2,-1],[-1,0,-1,2]]
    assert not E.sum(axis=1).any() and g.sum()%2==0
    unions=[]; fails=[]
    for mask in range(1,31):
        S=sum((sets[i] for i in range(5) if mask>>i&1),[])
        energy=int(B[np.ix_(S,S)].sum()); t=int(g[S].sum()); bound=two_side_bound(len(C),len(S),t)
        if energy<bound: fails.append(mask)
        unions.append(dict(mask=mask,energy=energy,parity_bound=bound))
    det=int(sp.Matrix(C.tolist()).det()); assert det==-2598112
    indicator=np.zeros(len(C),dtype=np.int64); indicator[sets[1]+sets[2]+sets[3]+sets[4]]=1
    assert (C@indicator==4).all()
    scalar_checks=0
    for s in range(1,len(C)):
        for t in range(4*s,5*s+1):
            a,r=divmod(t,len(C)); expect=rounding(len(C),t)+2*int(r==0 and (a*s)%2==1)
            assert two_side_bound(len(C),s,t)==expect
            scalar_checks+=1
    assert not fails
    candidate=dict(det_C=det,det_B=det*det,scalar_checks=scalar_checks,order=len(C),min_degree=int(g.min()),max_degree=int(g.max()),degree_sum=int(g.sum()),gram=K.tolist(),loops=int(C.trace()),block_union_parity_failures=fails,block_union_checks=unions)
    return dict(counts=counts,atlas_examples=examples,control=control,candidate=candidate)
if __name__=='__main__': print(json.dumps(run(),indent=2,sort_keys=True))
