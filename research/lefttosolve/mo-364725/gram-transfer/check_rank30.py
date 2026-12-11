from check_rank29 import *
@lru_cache(None)
def star_moment(n,h,k,s0):
    M=n*(n-1); K=2*h; best=Q(0); j=n-k
    for s in [s0]:
        for T in range(n, s*k+(n-s)*(j+1)+(j if s else 0)+1):
            lo=max(0,T-(n-s)*(j+1)); hi=min(T,s*k+(j if s else 0))
            if lo>hi:continue
            x=max(lo,min(hi,T*s//n))
            R2=min(sqmin(y,s)+sqmin(T-y,n-s) for y in {x,min(hi,x+1)}) if s and s<n else sqmin(T,n)
            P=R2-T
            if P>M and K<M:off=K+sqmin(P-K,M-K)
            elif P>M:continue
            else:off=sqmin(P,M)
            S=sqmin(T,n)+off
            if S>T*T:continue
            root=isqrt((n-1)*(n*S-T*T)*10**12);L=(T+Q(root,10**6))/n
            best=max(best,L*((T-L)/(n-1))**(n-1))
    return best
@lru_cache(None)
def sqrt_up(x):
    return Q(isqrt((x.numerator*10**12)//x.denominator)+1,10**6)
@lru_cache(None)
def star_lap(n,k,s0):
    best=Q(0)
    for s in [s0]:
        # Group determinant permutations by the two forced off-diagonal matchings.
        v=sum(comb(n-k,s-t)*comb(n-s,k-t)*sqrt_up(gram(t))*sqrt_up(gram(n-k-s+t)) for t in range(max(0,k-(n-s),s-(n-k)),min(s,k)+1))
        best=max(best,v*v)
    return best
@lru_cache(None)
def geom3(n,m):
    best=refined_overlap(n,max(nonedges(n,2),codegree_nonedges(n,2)),n,n)
    for k in range(3,n+1):
        h=max((n-k)*(k-2)+nonedges(n-k,k),codegree_nonedges(n,k))
        lap=comb(n,k)**2*gram(n-k)
        s=min(refined_overlap(n,h,min(n,m),n-k+1),max(min(star_moment(n,h,k,q),star_lap(n,k,q)) for q in range(min(m,n)+1)))
        t=refined_overlap(n,h,0,n-k+2)
        best=max(best,s,min(lap,t))
    return best
if __name__=='__main__':
    old=[x for x in cuts(30)[1] if 2**(2*(x[2]-x[3]))*3**(2*(x[2]-x[4]))<=geom2(x[2],max(x[5],x[6]))]
    assert old==[(28,26,24,10,13,14,15),(28,27,25,11,13,14,15),(30,21,21,6,14,15,14),(30,22,22,7,14,15,14),(30,23,23,8,14,15,14),(30,24,24,9,14,15,14)]
    remaining=[]
    for u,v,w,a,z,b,c in old:
        D=2**(2*(w-a))*3**(2*(w-z)); B=geom3(w,max(b,c))
        print((u,v,w,a,z,b,c),int(B)+1,D, B<D,flush=True)
        if B>=D:remaining.append((u,v,w,a,z,b,c))
    assert remaining==[(28,27,25,11,13,14,15),(30,23,23,8,14,15,14),(30,24,24,9,14,15,14)]
    print("PASS: three of six prior rank-30 cases excluded; rank 30 itself remains open.")
