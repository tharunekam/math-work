"""Exact integer/Fraction determinant bounds for the three rank-30 survivors.
Uses the unchanged rank-28/29/30 scripts as geometric and arithmetic inputs.
"""
from check_rank30 import *

@lru_cache(None)
def spectral(c,T,S):
    # ceil of the upper bound; rounding the large eigenvalue DOWN is safe
    # on the decreasing branch of L*((T-L)/(c-1))**(c-1).
    if c==0: return int(T==0)
    if T<c or S>T*T: return 0
    if c==1: return T
    R=(c-1)*(c*S-T*T)
    assert R>=0
    L=(Q(T)+Q(isqrt(R*10**12),10**6))/c
    v=L*((T-L)/(c-1))**(c-1)
    return -(-v.numerator//v.denominator)

@lru_cache(None)
def rect(c,T,R2,h=0):
    if c==0: return int(T==0)
    if c==1: return T
    P=R2-T; M=c*(c-1); K=2*h
    assert P>=0
    if P>M and K<M: off=K+sqmin(P-K,M-K)
    elif P>M: return 0
    else: off=sqmin(P,M)
    return spectral(c,T,sqmin(T,c)+off)

@lru_cache(None)
def splitR(n,s,T,lo,hi):
    if lo>hi:return None
    if s==0 or s==n:return sqmin(T,n)
    x=max(lo,min(hi,T*s//n))
    return min(sqmin(y,s)+sqmin(T-y,n-s) for y in {x,min(hi,x+1)})

@lru_cache(None)
def groups(n,k,s,typ):
    j=n-k; a={};b={}
    for x in range(k,(2*n if typ=='top' else s*k+n-s)+1):
        R=sqmin(x,n) if typ=='top' else splitR(n,s,x,max(0,x-(n-s)),min(x,s*k))
        if R is not None:a[x]=rect(k,x,R)
    for y in range(j,(n*j if typ=='top' else (n-s)*j+(j if s else 0))+1):
        R=sqmin(y,n) if typ=='top' else splitR(n,s,y,max(0,y-(n-s)*j),min(y,j if s else 0))
        if R is not None:b[y]=rect(j,y,R,nonedges(j,k))
    return a,b

@lru_cache(None)
def stronger(n,k):
    # Count wedges in the graph of column labels after partitioning by a maximum clique.
    j=n-k; C=comb(n,2); K=comb(k,2)
    assert j>0
    for E in range(C,K-1,-1):
        for d in range(min(2*j,E-K)+1):
            e=E-K-d
            if e<0 or e>comb(j,2):continue
            W=(sqmin(2*K+d,k)+sqmin(2*e+d,j)-2*E)//2
            upper=2*(k-2)*E+4*(C-E)-(k-2)*K+d//2
            if W<=upper:return C-E
    raise AssertionError

@lru_cache(None)
def outside_nonedges(n,k):
    # The outside graph has some actual maximum clique size <= k.
    if n<=1:return 0
    if k>=n:return 0
    return min([max(nonedges(n,2),codegree_nonedges(n,2))]+
               [max((n-r)*(r-2)+nonedges(n-r,r),codegree_nonedges(n,r),stronger(n,r))
                for r in range(3,k+1)])

@lru_cache(None)
def wedges(n,k):
    j=n-k; C=comb(n,2); K=comb(k,2); J=comb(j,2)
    assert j>0
    for E in range(C,K-1,-1):
        for d in range(min(2*j,E-K)+1):
            e=E-K-d
            if e<0 or e>J-outside_nonedges(j,k):continue
            W=(sqmin(2*K+d,k)+sqmin(2*e+d,j)-2*E)//2
            upper=2*(k-2)*E+4*(C-E)-(k-2)*K+d//2
            Woo=(sqmin(2*e,j)-2*e+sqmin(d,k)-d)//2
            if Woo>2*(k-2)*e+4*(J-e):continue
            if W<=upper:return C-E
    raise AssertionError

@lru_cache(None)
def caprect(n,k,T,R2,h,U,x):
    # Diagonal square sum uses the two column traces.  Within-clique
    # ordered overlaps have sum <= U; all K nonedge slots are outside it.
    P=R2-T; M=n*(n-1); K=2*h; C=k*(k-1); J=M-K-C
    diag=sqmin(x,k)+sqmin(T-x,n-k)
    if P<=M:return spectral(n,T,diag+sqmin(P,M))
    if K==M:return 0
    if U*(M-K)>=C*(P-K):return spectral(n,T,diag+K+sqmin(P-K,M-K))
    if J==0:return 0
    return spectral(n,T,diag+K+sqmin(U,C)+sqmin(P-K-U,J))

@lru_cache(None)
def fischer(n,k,s,typ):
    j=n-k; assert j>0
    h=max(j*(k-2)+nonedges(j,k),codegree_nonedges(n,k),stronger(n,k),wedges(n,k))
    a,b=groups(n,k,s,typ); best=0
    full={}
    for T in range(n,n*n+1):
        R=capped_sum_sq(n,T,0,j+2) if typ=='top' else splitR(n,s,T,max(0,T-(n-s)*(j+1)),min(T,s*k+(j if s else 0)))
        if R is not None: full[T]=(R,rect(n,T,R,h))
    for x,A in a.items():
        z=min(x,s*k); d,r=divmod(z,k)
        U=x if typ=='top' else d*k*(k-1)+r*(r-1)
        for y,B in b.items():
            T=x+y; R,V=full.get(T,(0,0)); v=min(A*B,V)
            if v<=best:continue
            if typ=='star':
                lo=max(0,x-(n-s))+max(0,y-(n-s)*j)
                hi=min(x,s*k)+min(y,j if s else 0)
                R=splitR(n,s,T,lo,hi)
                if R is None:continue
            v=min(v,caprect(n,k,T,R,h,U,x),rect(n,T,R,h))
            best=max(best,v)
    return best

@lru_cache(None)
def geom4(n,m):
    # For k<=2 and k=n retain the preceding bound, not a new extrapolation.
    best=refined_overlap(n,max(nonedges(n,2),codegree_nonedges(n,2)),n,n)
    for k in range(3,n+1):
        h=max((n-k)*(k-2)+nonedges(n-k,k),codegree_nonedges(n,k))
        s=max(min(star_moment(n,h,k,q),star_lap(n,k,q),fischer(n,k,q,'star') if k<n else gram(n)) for q in range(min(m,n)+1))
        t=min(comb(n,k)**2*gram(n-k),refined_overlap(n,h,0,n-k+2),fischer(n,k,0,'top') if k<n else gram(n))
        best=max(best,min(s,refined_overlap(n,h,min(n,m),n-k+1)),t)
    return best

if __name__=='__main__':
    cases=[(28,27,25,11,13,14,15),(30,23,23,8,14,15,14),(30,24,24,9,14,15,14)]
    remaining=[]
    for u,v,w,a,z,b,c in cases:
        D=2**(2*(w-a))*3**(2*(w-z)); B=geom4(w,max(b,c))
        print((u,v,w,a,z,b,c),int(B)+1,D,B<D,flush=True)
        if B>=D:remaining.append((u,v,w,a,z,b,c))
    assert not remaining,remaining
    print('PASS: all three remaining rank-30 cases excluded.')
