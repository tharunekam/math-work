from check_rank28 import *
@lru_cache(None)
def codegree_nonedges(n,k):
    # Adjacent labels have at most 2(k-2) common neighbors;
    # nonadjacent labels have at most 4 common neighbors.
    C=comb(n,2)
    for E in range(C,-1,-1):
        if n==0:return 0
        d,r=divmod(2*E,n)
        if (n-r)*comb(d,2)+r*comb(d+1,2)<=2*(k-2)*E+4*(C-E):
            return C-E
    raise AssertionError
@lru_cache(None)
def sqmin(t,n):
    if not n:return 0 if t==0 else None
    a,r=divmod(t,n);return (n-r)*a*a+r*(a+1)**2
@lru_cache(None)
def capped_sum_sq(n,T,m,cap):
    # m unrestricted rows, n-m capped. Use worst allowed row configuration.
    # Equal-as-possible distribution is optimal unless cap binds.
    if T>m*n+(n-m)*cap:return None
    if T<=n*cap:return sqmin(T,n)
    return (n-m)*cap**2+sqmin(T-(n-m)*cap,m)
@lru_cache(None)
def refined_overlap(n,h,m,cap):
    M=n*(n-1);K=2*h;best=Q(0)
    for T in range(n,n*n+1):
        R2=capped_sum_sq(n,T,m,cap)
        if R2 is None:continue
        P=R2-T # column pair overlaps
        if P>M and K<M:
            off=K+sqmin(P-K,M-K)
        elif P>M and K==M:continue
        else:off=sqmin(P,M)
        S=sqmin(T,n)+off # column Gram diagonal
        if S>T*T:continue
        R=(n-1)*(n*S-T*T); scale=10**6
        root=isqrt(R*scale**2);L=(T+Q(root,scale))/n
        best=max(best,L*((T-L)/(n-1))**(n-1))
    return best
@lru_cache(None)
def geom2(n,m):
    best=refined_overlap(n,max(nonedges(n,2),codegree_nonedges(n,2)),n,n)
    for k in range(3,n+1):
        h=max((n-k)*(k-2)+nonedges(n-k,k),codegree_nonedges(n,k))
        lap=comb(n,k)**2*max(gram(min(k,m)),3**k)*gram(n-k)
        # Separate the clique types in the Gram bound
        s=refined_overlap(n,h,min(n,m),n-k+1)
        t=refined_overlap(n,h,0,n-k+3)
        best=max(best,min(lap,max(s,t)))
    return best
if __name__=='__main__':
    for r in range(30):
        baseline, old = cuts(r)
        new = [x for x in old if 2**(2*(x[2]-x[3]))*3**(2*(x[2]-x[4]))<=geom2(x[2],max(x[5],x[6]))]
        assert not new,(r,new)
    print('PASS: no failed cut through rank 29')
    for u,v,w,a,z,b,c in cuts(29)[1]:
        D=2**(2*(w-a))*3**(2*(w-z)); bound=geom2(w,max(b,c))
        assert bound<D
        print((u,v,w,a,z,b,c),int(bound)+1,D)
    old=cuts(30)[1]
    new=[x for x in old if 2**(2*(x[2]-x[3]))*3**(2*(x[2]-x[4]))<=geom2(x[2],max(x[5],x[6]))]
    print('Rank 30:',len(old),'old survivors,',len(new),'new survivors:',new)
