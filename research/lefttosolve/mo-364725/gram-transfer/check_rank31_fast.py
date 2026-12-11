"""Rank-31 obstruction census; same proved bounds, skip dominated cases.
Integer ceilings replace exact rational spectral values only in Fischer's
rectangle routine (identical to its existing ceiling). No Lean claim.
"""
import check_rank30_fischer as f
from check_rank30_fischer import *

@lru_cache(None)
def spectral_integer(c,T,S):
    if c==0: return int(T==0)
    if T<c or S>T*T: return 0
    if c==1: return T
    scale=10**6
    R=(c-1)*(c*S-T*T)
    assert R>=0
    den=c*scale
    num=T*scale+isqrt(R*scale*scale)
    a=num*(T*den-num)**(c-1)
    b=den**c*(c-1)**(c-1)
    return (a+b-1)//b
f.spectral=spectral_integer

@lru_cache(None)
def geom4_fast(n,m):
    best=refined_overlap(n,max(nonedges(n,2),codegree_nonedges(n,2)),n,n)
    for k in range(3,n+1):
        h=max((n-k)*(k-2)+nonedges(n-k,k),codegree_nonedges(n,k))
        sc=refined_overlap(n,h,min(n,m),n-k+1)
        cand=sorted((min(sc,star_moment(n,h,k,q),star_lap(n,k,q)),q) for q in range(min(m,n)+1))
        for B,q in reversed(cand):
            if B<=best:break
            best=max(best,min(B,fischer(n,k,q,'star') if k<n else gram(n)))
        t=min(comb(n,k)**2*gram(n-k),refined_overlap(n,h,0,n-k+2))
        if t>best:best=max(best,min(t,fischer(n,k,0,'top') if k<n else gram(n)))
    return best

if __name__=='__main__':
    baseline,old=cuts(31)
    print('baseline',baseline,'prior survivors',len(old),flush=True)
    first=[]
    for x in old:
        u,v,w,a,z,b,c=x; D=2**(2*(w-a))*3**(2*(w-z))
        if D<=geom3(w,max(b,c)):first.append(x)
    print('geom3 survivors',len(first),first,flush=True)
    remaining=[]
    for x in sorted(first,key=lambda x:(x[2],max(x[5:]),-2**(2*(x[2]-x[3]))*3**(2*(x[2]-x[4])))):
        u,v,w,a,z,b,c=x; D=2**(2*(w-a))*3**(2*(w-z)); B=geom4_fast(w,max(b,c))
        print(x,int(B)+1,D,B<D,flush=True)
        if B>=D:remaining.append(x)
    print('remaining under earlier support bounds',len(remaining),remaining,flush=True)
    # New order-31 sparse-support lemma gives B_3(31) >= 1+B_3(28)=17.
    assert 1+B3[28]==17
    improved=[x for x in remaining if x[1]!=31 or x[6]>=17]
    assert len(remaining)==10 and len(improved)==9
    print('remaining after order-31 support lemma',len(improved),improved,flush=True)
