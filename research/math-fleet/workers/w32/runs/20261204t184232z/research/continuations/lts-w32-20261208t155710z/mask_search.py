"""Finite exact palette optimization in correlated two-block Gaussian masks (research only)."""
from math import gcd,isqrt,prod,exp,log
from itertools import product
from collections import Counter
import random,json
from bisector_exact import N,mul,split,dist

BLOCKS=[[5,13,17],[101,109,113]]
PS=sum(BLOCKS,[]); Q=prod(PS)
WORDS=list(product(*BLOCKS))

def pools(T):
    R=isqrt(T); us=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if 0<N((x,y))<=T]
    ps={p:split(p) for p in PS}; pools=[]; seen=set()
    for word in WORDS:
        g=(1,0)
        for p in PS:
            x,y=ps[p]; g=mul(g,(x,-y if p in word else y))
        # Order by actual number of full-prime slots so we sample both wildcard and ordinary points.
        cs=[]
        for u in us:
            z=mul(g,u)
            if z in seen:continue
            seen.add(z); full=sum(N(u)%p==0 for p in PS)
            cs.append((z,full))
        pools.append(cs)
    return pools

def audit(A,B,T):
    n=len(A);assert len(B)==n and len(set(a for a,w in A+B))==2*n
    P=Counter(); minrow=n; maxfiber=0; covered=[float('inf')]*2; fullhist=Counter()
    for a,w in A+B:
        assert 0<N(a)<=Q*T and N(a)%Q==0
        fullhist[sum(N(a)%(Q*p)==0 for p in PS)]+=1
    for a,w in A:
        row=Counter()
        for b,v in B:
            d=dist(a,b);row[d]+=1;P[d]+=1
            for j,block in enumerate(BLOCKS):
                assert any(d%p==0 for p in block)
                covered[j]=min(covered[j],sum(log(p)/p for p in block if d%p==0))
        minrow=min(minrow,len(row));maxfiber=max(maxfiber,max(row.values()))
    for b,_ in B:
        row=Counter(dist(a,b) for a,_ in A);minrow=min(minrow,len(row));maxfiber=max(maxfiber,max(row.values()))
    return dict(n=n,K=len(P),gcd=gcd(*P),minrow=minrow,maxfiber=maxfiber,full_slot_hist=dict(sorted(fullhist.items())),min_covered_mass=covered,A_word_counts=dict(Counter(w for _,w in A)),B_word_counts=dict(Counter(w for _,w in B)))

def search(T,quota,steps,seed):
    rng=random.Random(seed); pp=pools(T); ordinary=[[z for z,f in p if f==0] for p in pp]; wild=[[z for z,f in p if f>0] for p in pp]
    # Maintain equal positive word quotas in each color and actual disjointness. Each pool is a disjoint set of coordinates.
    A=[];B=[]
    for w,p in enumerate(pp):
        zs=rng.sample([z for z,f in p],2*quota)
        A.extend((z,w) for z in zs[:quota]);B.extend((z,w) for z in zs[quota:])
    n=len(A); occupied={z for z,w in A+B}; P=Counter(dist(a,b) for a,w in A for b,v in B)
    initial=audit(A,B,T); best=(len(P),A[:],B[:]); accepted=0; improving=0
    for k in range(steps):
        side=rng.randrange(2); X,Y=(A,B) if side==0 else (B,A)
        i=rng.randrange(n); old,w=X[i]; src=wild[w] if wild[w] and rng.random()<.5 else ordinary[w]
        if not src:src=[z for z,f in pp[w]]
        z=rng.choice(src)
        if z in occupied:continue
        remove=Counter(dist(old,b) for b,v in Y); add=Counter(dist(z,b) for b,v in Y)
        change=0
        for d in remove.keys()|add.keys():change+=(P[d]-remove[d]+add[d]>0)-(P[d]>0)
        # No geometric surrogate in objective. Temperature schedule chosen for finite diagnostics.
        temp=8*(.05/8)**(k/steps)
        if change>0 and rng.random()>=exp(-change/temp):continue
        for d in remove.keys()|add.keys():
            P[d]+=add[d]-remove[d]
            if not P[d]:del P[d]
            else:assert P[d]>0
        occupied.remove(old);occupied.add(z);X[i]=(z,w);accepted+=1;improving+=change<0
        if len(P)<best[0] and gcd(*P)==1:best=(len(P),A[:],B[:])
    _,a,b=best; final=audit(a,b,T)
    assert final['K']==best[0] and final['gcd']==1
    return dict(T=T,quota=quota,seed=seed,steps=steps,pool_sizes=list(map(len,pp)),initial=initial,final=final,accepted=accepted,improving=improving,A=a,B=b)

if __name__=='__main__':
    cases=[search(T,quota,steps,seed) for T,quota,steps,seed in [(128,4,18000,74),(512,6,24000,75),(4096,8,32000,76)]]
    print(json.dumps(cases,indent=2))
