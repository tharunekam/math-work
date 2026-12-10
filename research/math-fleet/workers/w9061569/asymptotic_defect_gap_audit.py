"""Exact clean-opposite-set checks and sharp loop trades for the 4d asymptotic gap."""
import json, math, random
import numpy as np
try:
    import fixed_excess_completion_audit as baseline
except ModuleNotFoundError:
    import erdos552_fixed_excess_completion_audit as baseline

stats=dict(matrix_controls=0, opposite_set_checks=0, exterior_witness_checks=0,
           dense_loop_trades=[], prime_line_trades=[], scalar_threshold_checks=0)

def audit_matrix(B):
    n=len(B);d=int(B[0].sum())
    assert n==d*d-d+1 and np.array_equal(B,B.T) and np.all(B.sum(1)==d)
    E=B@B-(d-1)*np.eye(n,dtype=np.int64)-np.ones_like(B)
    assert np.array_equal(B@E,E@B) and not np.any(E.sum(1)) and not np.any(np.diag(E))
    S=np.any(E,axis=1);r=B[:,S].sum(1);pi=np.maximum(E,0).sum(1)
    for i,j in zip(*np.nonzero(E)):
        C=(E[:,j]*E[i,j]<0)
        ext=np.flatnonzero(~S & (B[:,i]==1))
        assert np.all(B[np.ix_(ext,C)].sum(1)>=1)
        assert len(ext)==d-r[i]
        assert len(ext)<=int(C.sum())+int(pi[i])
        stats['opposite_set_checks']+=1
        stats['exterior_witness_checks']+=len(ext)
    stats['matrix_controls']+=1
    return int(pi.sum()),int(S.sum())

def prime_line(v,q):
    a,b,c=v;out=set()
    if c:
        inv=pow(c,-1,q)
        out.update((1,x,(-a-b*x)*inv%q) for x in range(q))
        out.add((0,1,-b*inv%q))
    elif b:
        out.update((1,-a*pow(b,-1,q)%q,y) for y in range(q))
        out.add((0,0,1))
    else:
        assert a
        out.update((0,1,y) for y in range(q));out.add((0,0,1))
    return out

def threshold(d):
    t=math.isqrt(d-1)+1;k=4*t
    assert (t-1)**2<d<=t*t
    assert d>36*t
    # d-2k > 12d^2/k^2 + 4d/(k+1), denominators cleared.
    assert (d-2*k)*k*k*(k+1)>12*d*d*(k+1)+4*d*k*k
    return t,4*d-32*t-2

def run():
    rng=random.Random(55224)
    for q,poly in [(4,7),(8,11),(16,19)]:
        B,_=baseline.polarity(q,poly);d=q+1
        absolute=np.flatnonzero(np.diag(B));i,j=next((int(i),int(j)) for i in absolute for j in absolute if i<j and B[i,j]==0)
        C=B.copy();C[i,i]=C[j,j]=0;C[i,j]=C[j,i]=1
        p,m=audit_matrix(C)
        assert (p,m)==(4*d-8,2*d-2)
        stats['dense_loop_trades'].append(dict(q=q,d=d,p=p,m=m))
        for _ in range(8):
            assert baseline.switch(B,list(range(len(B))),rng)
            audit_matrix(B)
    # Exact affected rows of actual prime-field polarity loop trades; no dense
    # matrix at orders of millions is materialized. The original plane identity
    # follows from the finite-field line intersection argument in the proof.
    for q in (1601,2003,10007):
        assert all(q%a for a in range(2,math.isqrt(q)+1))
        roots={a*a%q:a for a in range(q)}
        iso=[(1,a,roots[(-1-a*a)%q]) for a in range(q) if (-1-a*a)%q in roots]
        i=iso[0];j=next(w for w in iso[1:] if sum(x*y for x,y in zip(i,w))%q)
        I,J=prime_line(i,q),prime_line(j,q);d=q+1
        assert len(I)==len(J)==d and len(I&J)==1 and i in I-J and j in J-I
        plus=I-J-{i};minus=J-I-{j}
        assert len(plus)==len(minus)==d-2
        # Rank-two error has two nonzero entries of opposite signs per light row,
        # and d-2 positive plus d-2 negative entries per heavy row.
        p=2*(len(plus)+len(minus));m=2+len(plus)+len(minus)
        assert (p,m)==(4*d-8,2*d-2)
        t,lower=threshold(d);assert lower<=p
        stats['prime_line_trades'].append(dict(q=q,d=d,order=q*q+q+1,p=p,m=m,lower=lower))
    for d in range(1600,100001):
        threshold(d);stats['scalar_threshold_checks']+=1
    print(json.dumps(stats,indent=2,sort_keys=True))
if __name__=='__main__':run()
