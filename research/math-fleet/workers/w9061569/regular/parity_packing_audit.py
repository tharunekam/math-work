"""Exact audit of mixed-energy joint parity, including a global separation."""
import itertools as it
import json
import numpy as np


def certify(C, loopless=False):
    assert (C == C.T).all() and ((C == 0) | (C == 1)).all()
    if loopless:
        assert not C.diagonal().any()
    pairs = set()
    for row in C:
        for pair in it.combinations(np.flatnonzero(row).tolist(), 2):
            assert pair not in pairs
            pairs.add(pair)
    return len(pairs)


def inverse_mod(C, p):
    n = len(C)
    M = np.hstack([C.copy() % p, np.eye(n, dtype=np.int64)])
    det = 1
    for c in range(n):
        rows = np.flatnonzero(M[c:, c])
        assert len(rows)
        i = c + rows[0]
        if i != c:
            M[[i,c]] = M[[c,i]]
            det = -det
        a = int(M[c,c]); det = det*a % p
        M[c,c:] = M[c,c:] * pow(a,-1,p) % p
        ix = np.flatnonzero(M[:,c]); ix = ix[ix != c]
        x = M[ix,c].copy()
        M[ix,c:] = (M[ix,c:] - x[:,None]*M[c,c:]) % p
    V = M[:,n:]
    for k,row in enumerate(C):
        assert np.array_equal(V[np.flatnonzero(row)].sum(axis=0)%p,(np.arange(n)==k).astype(int))
    return V,det%p


def old_joint_check(C, solutions):
    checks = {2:0,3:0}; opposite=0
    for r in [2,3]:
        for ids in it.combinations(range(len(solutions)),r):
            W = np.column_stack([solutions[i][0] for i in ids])
            if np.max(W.sum(axis=1)) > 1:
                continue
            E = np.column_stack([solutions[i][1] for i in ids]); K=E.T@E
            checks[r]+=1
            if r==2:
                assert K[0,1] in [-2,-1,0,1]
                opposite += int(K[0,1]==-2)
            else:
                a,b,c=(int(K[0,1]),int(K[1,2]),int(K[0,2]))
                assert sum(x!=0 for x in [a,b,c]) != 2
                if a*b*c:
                    assert a*b*c==1
    return dict(disjoint_pairs=checks[2],disjoint_triples=checks[3],opposite_pairs=opposite)


def packing(K, group, signs, exceptional):
    from math import isqrt
    group=list(group); signs=list(map(int,signs)); out={}
    for b in exceptional:
        E=int(K[b,b]); vals={}
        for target in [False,True]:
            costs=[]
            for x in range(-isqrt(E),isqrt(E)+1):
                ys=[x-e*int(K[i,b]) for i,e in zip(group,signs)]
                cost=x*x+sum(y*y+abs((e if target else 0)-y) for y,e in zip(ys,signs))
                costs.append((cost,x))
            vals[str(target)]=dict(minimum=min(costs)[0],feasible_q=[x for cost,x in costs if cost<=E])
        out[int(b)]=dict(energy=E,**vals)
    return out

def coarsenings(K):
    # Every partial partition of the ten full fibers. A clique of size >=3
    # consists of singleton cells 0..7 (the inverse census proves this).
    K=K.tolist(); n=len(K)
    E=[sum(K[i][j] for i in range(n) if mask>>i&1 for j in range(n) if mask>>j&1) for mask in range(1<<n)]
    def parts(mask):
        if not mask:
            yield (); return
        low=mask&-mask; rem=mask^low; sub=rem
        while True:
            for P in parts(rem^sub): yield (low|sub,)+P
            if not sub: break
            sub=(sub-1)&rem
    checked=critical=0
    for mask in range(1<<n):
        for P in parts(mask):
            good=[p.bit_length()-1 for p in P if p&(p-1)==0 and p<256]
            t=len(good)
            if t<3: continue
            checked+=1
            if E[mask]>=t: continue
            critical+=1
            cap=t+abs(sum(1 if i<4 else -1 for i in good))
            assert any(E[p]>=max(cap,t+p.bit_count()%2) for p in P if p.bit_count()>1 or p>=256)
    return dict(eligible_partial_partitions=checked,critical=critical)

def candidate():
    q=113; D=10; p=127
    z,w,u,*v=[14,16,15,110,25,48,69,72,73,79,27]
    moves=[[(v[i],z)] if i<4 else [(z,v[i])] for i in range(8)]
    moves += [[(v[0],v[2]),(v[1],v[3]),(w,u)],[(v[4],v[0]),(v[5],v[0]),(v[6],v[1]),(v[7],v[1]),(u,w)]]
    P=[(i,y) for i in range(D+1) for y in range(q) if (i,y)!=(0,0)]
    ix={v:i for i,v in enumerate(P)}; N=len(P)
    X=np.array([x for x,y in P]); Y=np.array([y for x,y in P])
    C=((Y[:,None]+Y[None,:]-X[:,None]*X[None,:])%q==0).astype(np.int64)
    for i,m in enumerate(moves,1):
        for a,b in m:
            l,j,k=ix[0,a],ix[i,-a%q],ix[0,b]
            assert C[l,j] and not C[k,j]
            C[l,j]=C[j,l]=0; C[k,j]=C[j,k]=1
    pairs=certify(C); g=C.sum(axis=1)
    assert (g.min(),g.max(),int(C.trace()),int(g.sum())%2)==(10,11,10,0)
    assert int((g==10).sum())==10
    E=np.column_stack([C[:,X==i].sum(axis=1)-1 for i in range(1,D+1)])
    K=E.T@E
    assert K.diagonal().tolist()==[2]*8+[6,14]
    signs=np.array([1]*4+[-1]*4)
    assert np.array_equal(K[:8,:8],np.eye(8,dtype=int)+np.outer(signs,signs))
    assert not E.sum(axis=1).any()
    U=(X>0).astype(np.int64); assert (C@U==D).all()
    V,det=inverse_mod(C,p)
    # Exhaust all odd integral-mean energy-two indicators. The equation
    # 10 |S| = a*10*q + sum_U z forces both root endpoints on the same side.
    solutions=[]; records=[]; initial=0
    for a in range(1,D,2):
        p1,p2=np.where((X[:,None]>0)==(X[None,:]>0))
        keep=p1!=p2; p1,p2=p1[keep],p2[keep]; initial+=len(p1)
        for k in range(N):
            vals=(a*pow(D,-1,p)*U[k]+V[k,p1]-V[k,p2])%p
            keep=vals<=1; p1,p2=p1[keep],p2[keep]
            if not len(p1): break
        for i,j in zip(p1,p2):
            x=(a*pow(D,-1,p)*U+V[:,i]-V[:,j])%p; zz=C@x-a
            assert int(x.sum())==q*a and int(x@g)==N*a and int(zz@zz)==2 and zz.sum()==0
            assert all(int(x[X==k].sum()) in [0,int((X==k).sum())] for k in range(D+1))
            solutions.append((x,zz))
            records.append(dict(mean=a,positive=P[i],negative=P[j],fibers=[k for k in range(D+1) if x[X==k].any()]))
    assert len(solutions)==16
    assert all(x[0].sum() in (q,9*q) for x in solutions)
    old=old_joint_check(C,solutions)
    pp=packing(K,range(8),signs,[8,9]); assert all(not v["True"]["feasible_q"] for v in pp.values())
    assert max(K[8,8],K[9,9])>=8
    # Certify all scalar rounding envelopes for every 10s <= t <= 11s.
    # Balanced counts can be distributed with any internal sum in [lo,hi].
    # If a is integral and as odd, shift one unit out of S, costing exactly 2.
    scalar=corrections=0
    for s in range(1,N):
        for t in range(D*s,(D+1)*s+1):
            a,r=divmod(t,N); lo=a*s+max(0,r-(N-s)); hi=a*s+min(r,s)
            if r==0 and (a*s)%2:
                u0=a*s-1
                assert a>=1 and 0<=u0<=s*(s-1) and 0<=t-u0<=s*(N-s)
                corrections+=1
            else:
                u0=lo+lo%2
                assert u0<=hi and 0<=u0<=s*(s-1) and 0<=t-u0<=s*(N-s)
            scalar+=1
    return dict(order=N,degree_counts={10:10,11:N-10},loop_count=int(C.trace()),
                codegree_pairs=pairs,gram=K.tolist(),total_deviation_energy=0,
                modulus=p,determinant_mod_p=det,scalar_cases=scalar,scalar_corrections=corrections,
                root_pairs_examined=initial,eligible_sets=records,old_joint=old,previous_capacity_coarsenings=coarsenings(K),
                cluster_size=8,maximum_remaining_energy=14,packing=packing(K,range(8),signs,[8,9]),
                offset=25,ramsey_n=N-D)


def actual():
    q=127; xs=[0,12,122,113,97,39,95,85]; D=len(xs)
    P=[(i,y) for i in range(D) for y in range(q)]; ix={p:i for i,p in enumerate(P)}
    X=np.array([xs[i] for i,y in P]);Y=np.array([y for i,y in P])
    A=((Y[:,None]+Y[None,:]-X[:,None]*X[None,:])%q==0).astype(np.int64)
    np.fill_diagonal(A,0)
    def add(a,b):
        i,j=ix[a],ix[b]; assert i!=j and A[i,j]==0; A[i,j]=A[j,i]=1
    def rem(a,b):
        i,j=ix[a],ix[b];assert A[i,j];A[i,j]=A[j,i]=0
    for i in [1,2,3]: add((0,20),(i,xs[i]**2*pow(2,-1,q)%q))
    for i in [4,5,6]: rem((0,20),(i,107))
    for a,b in [((5,62),(6,4)),((4,107),(0,0)),((7,120),(6,107)),((4,69),(5,107))]:add(a,b)
    pairs=certify(A,True); assert (A.sum(axis=1)==D).all()
    Z=np.column_stack([A[:,i*q:(i+1)*q].sum(axis=1)-1 for i in range(D)]);K=Z.T@Z
    assert not Z.sum(axis=1).any() and not Z.sum(axis=0).any()
    assert K.diagonal().tolist()==[6,2,2,2,4,4,4,2]
    assert (K[1:4,1:4]==np.eye(3,dtype=int)+1).all()
    # Three positive star roots require six units in target column 0.
    assert K[0,0]==3+abs(3)
    pp=packing(K,range(1,4),[1,1,1],[0,4,5,6]); assert pp[0]["True"]["feasible_q"]
    anchor=next(v for v in np.flatnonzero(Z[:,1]) if all(Z[v,i]==1 for i in [1,2,3]))
    others=[i for i in range(D) if i not in [1,2,3]]
    assert anchor//q==0 and sum(int(Z[anchor,b]) for b in others)==-3
    direct=[]
    for b in others:
        x=int(Z[anchor,b]); ys=[x-int(K[i,b]) for i in [1,2,3]]
        cost=x*x+sum(y*y+abs(int(b==0)-y) for y in ys)
        assert cost<=K[b,b]
        direct.append(dict(column=b,anchor_value=x,budget=cost,energy=int(K[b,b])))
    return dict(packing=pp,actual_anchor=divmod(int(anchor),q),direct_budgets=direct,order=len(A),degree=D,codegree_pairs=pairs,gram=K.tolist(),
                block_sums=Z.reshape(D,q,D).sum(axis=1).tolist(),cluster_size=3,
                target_column=0,target_energy=6,signed_capacity=6,sharp=True)


if __name__=='__main__': print(json.dumps(dict(candidate=candidate(),actual=actual()),indent=2,sort_keys=True))
