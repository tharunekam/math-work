"""Research only. Actual integer masks, full cross palettes and bisector CRT caps."""
from math import gcd, isqrt, prod
from itertools import product, combinations
from collections import Counter, defaultdict
import json

def N(z): return z[0]*z[0]+z[1]*z[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def dist(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2
def split(p):
    assert p%4==1 and all(p%d for d in range(2,isqrt(p)+1))
    return next((x,isqrt(p-x*x)) for x in range(1,isqrt(p)+1) if isqrt(p-x*x)**2==p-x*x)

def ceildiv(a,b): return -((-a)//b)
def egcd(a,b):
    if not b:return abs(a),1 if a>=0 else -1,0
    g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y

def roots(ps,e,h):
    # count roots for a0+k*e of N modulo each p, without finding a0.
    M=N(e)
    return [p if M%p==0 and h%p==0 else 2 if M%p and h%p else 1 for p in ps]

def certificate(ps,q,T,b,c,brute_roots=False):
    dx,dy=b[0]-c[0],b[1]-c[1]; g=gcd(dx,dy)
    d=(dx//g,dy//g); e=(-d[1],d[0]); M=N(e)
    v=N(b)-N(c)
    if v%(2*g):return 0,0,0,[],0
    h=v//(2*g)
    # determinant(a,e)=dot(a,d)=h. Norm radius may leave no point.
    rad=q*T*M-h*h
    if rad<0:return 0,0,0,[],0
    m,s,t=egcd(*d);assert m==1
    a0=(s*h,t*h); dot=a0[0]*e[0]+a0[1]*e[1]
    # M*N(a) = (dot+k*M)^2+h^2, exact interval of integer k.
    R=isqrt(rad); lo=ceildiv(-R-dot,M); hi=(R-dot)//M
    if hi<lo:return 0,0,0,[],0
    counts=roots(ps,e,h); forced=prod(p for p in ps if h%p==0 and M%p)
    # R_forced divides N(a)/q, so no nonzero point when R_forced > T.
    if forced>T:return 0,0,forced,counts,hi-lo+1
    cap=hi-lo+1; crt_cap=cap
    residues=[(0,1)]
    # Exact count, using direct local roots and CRT. Only use for moderate prime alphabets.
    for p,nr in zip(ps,counts):
        if nr==p:
            if brute_roots: assert all(N((a0[0]+k*e[0],a0[1]+k*e[1]))%p==0 for k in range(p))
            continue
        # norm factors split; use the two Gaussian roots of -1.
        x,y=split(p); j=x*pow(y,-1,p)%p
        rr=set()
        for j0 in [j,-j]:
            aa=(a0[0]+j0*a0[1])%p; ee=(e[0]+j0*e[1])%p
            if ee:rr.add((-aa*pow(ee,-1,p))%p)
            else:assert aa!=0 # otherwise polynomial identically zero
        assert len(rr)==nr
        if brute_roots:assert rr=={k for k in range(p) if N((a0[0]+k*e[0],a0[1]+k*e[1]))%p==0}
        residues=[(r+m*((z-r)*pow(m,-1,p)%p),m*p) for r,m in residues for z in rr]
    for mask in range(1<<len(ps)):
        mod=prod(p for i,p in enumerate(ps) if (mask>>i)&1 and counts[i]!=p)
        rcount=prod(counts[i] for i,p in enumerate(ps) if (mask>>i)&1 and counts[i]!=p)
        crt_cap=min(crt_cap,rcount*(1+(hi-lo)//mod))
    exact=sum((hi-r)//m-(lo-1-r)//m for r,m in residues)
    # Zero point excluded from both colors, and is included iff h=0.
    exact-=int(h==0)
    assert 0<=exact<=crt_cap
    return exact,crt_cap,forced,counts,hi-lo+1

def coordinates(ps,T):
    fs=[split(p) for p in ps]; q=prod(ps); R=isqrt(T)
    us=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if 0<N((x,y))<=T]
    pts=set()
    for bits in product([0,1],repeat=len(ps)):
        a=(1,0)
        for (x,y),k in zip(fs,bits):a=mul(a,(x,(-1 if k else 1)*y))
        pts.update(mul(a,u) for u in us)
    assert all(N(a)%q==0 and 0<N(a)<=q*T for a in pts)
    # central symmetry gives disjoint equal masks; no palette estimates used to choose points.
    A=sorted(a for a in pts if a[0]<0 or (a[0]==0 and a[1]<0))
    B=sorted(a for a in pts if a not in set(A))
    assert len(A)==len(B) and not set(A)&set(B)
    return A,B

def audit(ps,T):
    q=prod(ps); A,B=coordinates(ps,T); n=len(A); P=set(); inc=Counter(); minrow=n; maxfiber=0
    for a in A:
        row=defaultdict(list)
        for i,b in enumerate(B):
            v=dist(a,b);P.add(v);row[v].append(i)
        minrow=min(minrow,len(row));maxfiber=max(maxfiber,max(map(len,row.values())))
        for ids in row.values():inc.update(combinations(ids,2))
    capsum=exsum=0; stats=Counter(); largest=0; best=None
    for i,j in combinations(range(n),2):
        b,c=B[i],B[j]; ex,cap,F,counts,L=certificate(ps,q,T,b,c)
        k=inc[i,j];assert k<=ex<=cap
        capsum+=min(n,cap);exsum+=min(n,ex);largest=max(largest,k)
        stats['pairs']+=1;stats['nonzero_exact']+=ex>0;stats['actual']+=k>0
        stats['forced_gt_T']+=F>T;stats['forced_nontrivial']+=F>1
        stats['two_root_primes']+=sum(x==2 for x in counts)
        stats['free_primes']+=sum(x==p for x,p in zip(counts,ps))
        stats['one_root_primes']+=sum(x==1 for x in counts)
        if k>1 and (best is None or k>best['incidence']):
            best=dict(b=b,c=c,incidence=k,exact=ex,cap=cap,forced=F,counts=counts,interval_length=L)
    # Cauchy-Schwarz across all n rows; upper bound actual collisions by pair caps.
    lower=(n**3+n*n+2*exsum-1)//(n*n+2*exsum)
    assert len(P)>=lower
    return dict(ps=ps,q=q,T=T,n=n,K=len(P),gcd=gcd(*P),mixed_pairs=n*n,minrow=minrow,maxfiber=maxfiber,actual_collision_incidence=sum(inc.values()),max_pair_incidence=largest,CRT_cap_sum=capsum,exact_full_disk_cap_sum=exsum,K_lower=lower,stats=dict(stats),example=best)

def main():
    return [audit(ps,T) for ps,T in [([5,13],20),([5,13,17],24),([5,13,101,109],8),([5,13,17,101,109,113],3)]]
if __name__=='__main__':print(json.dumps(main(),indent=2))
