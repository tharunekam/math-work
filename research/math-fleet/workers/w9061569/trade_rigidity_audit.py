"""Exact regression of rank-two defect recovery and the concentration constants."""
import itertools,json,random,math
import numpy as np
try:
    from fixed_excess_completion_audit import polarity,switch
except ModuleNotFoundError:
    from erdos552_fixed_excess_completion_audit import polarity,switch

stats=dict(full_matrices=0,rank_two_controls=0,other_defect_controls=0,exact_controls=0,forward_trades=0,inverse_trades=0,scalar_threshold_checks=0,rank_two_support_checks=0)
def inspect(B):
    n=len(B);d=int(B[0].sum());J=np.ones_like(B);I=np.eye(n,dtype=np.int64)
    assert n==d*d-d+1 and np.all(B.sum(1)==d) and np.array_equal(B,B.T)
    E=B@B-(d-1)*I-J;P=np.maximum(E,0).sum(1);p=int(P.sum());S=np.flatnonzero(P)
    assert not np.any(E.sum(1)) and not np.any(np.diag(E)) and np.array_equal(E@B,B@E)
    stats['full_matrices']+=1
    if not p:stats['exact_controls']+=1;return False
    candidates=S[np.count_nonzero(E[S],axis=1)==len(S)-2]
    for j,k in itertools.combinations(candidates,2):
        L=S[(S!=j)&(S!=k)]
        if E[j,k] or not len(L) or np.any(E[np.ix_(L,L)]):continue
        u=np.zeros(n,dtype=np.int64);u[j]=1;u[k]=-1
        a=E[:,j].copy();assert np.array_equal(E,np.outer(u,a)+np.outer(a,u))
        assert not a[j] and not a[k] and not a.sum()
        alpha=int((B@u)[j]);assert abs(alpha)==1
        assert np.array_equal(B@u,alpha*(u+a))
        assert np.array_equal(np.abs(a[L]),np.ones(len(L),dtype=np.int64))
        assert len(L)==2*d-4 and p==4*d-8
        C=B-alpha*np.outer(u,u)
        assert np.all((C==0)|(C==1)) and np.all(C.sum(1)==d)
        assert np.array_equal(C@C,(d-1)*I+J)
        stats['rank_two_controls']+=1;stats['rank_two_support_checks']+=len(L)
        return True
    stats['other_defect_controls']+=1
    return False

def scalar(d,t):
    assert (t-1)**2<d<=t*t and d>=4096*t and d>=1792
    assert 825*16<13*1024 and 33<64
    assert 13*d+32*t<16*d-128*t
    assert 128*(17*d+128*t+16)<=8*273*d
    assert 39585==273*145
    assert 32*(3*d-256*t-28)>=4*23*d
    assert 32*(7*d-256*t-112)>=8*27*d
    assert 5*23**2*16>39585 and 2*(23**2+27**2)*16>39585
    stats['scalar_threshold_checks']+=1

def run():
    rng=random.Random(552251)
    for q,poly in [(4,7),(8,11),(16,19)]:
        B,_=polarity(q,poly);inspect(B)
        for sign in [1,-1]:
            pairs=[(i,j) for i,j in itertools.combinations(range(len(B)),2) if B[i,i]==B[j,j] and B[i,i]-B[i,j]==sign]
            assert pairs
            for j,k in rng.sample(pairs,min(10,len(pairs))):
                u=np.zeros(len(B),dtype=np.int64);u[j]=1;u[k]=-1
                assert inspect(B-sign*np.outer(u,u))
                stats['forward_trades' if sign==1 else 'inverse_trades']+=1
        for _ in range(8):
            assert switch(B,list(range(len(B))),rng);inspect(B)
    for t in range(4098,54098):
        scalar((t-1)**2+1,t);scalar(t*t,t)
    print(json.dumps(stats,indent=2,sort_keys=True))
if __name__=='__main__':run()
