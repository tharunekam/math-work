from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import gcd,prod
import json

SEEDS=[(29,157,41),(101,541,137),(1009,5153,1117)]
CERTS=[(130,205,3),(140,31,3),(150,177,7),(160,141,5),(170,93,5),(180,7,3)]
PRIMES=[]
for m,k,a in CERTS:
    p=k*2**m+1
    assert (2**m)**2>p and pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//2,p)-1,p)==1
    PRIMES.append(p)

def run(seed,h,orthogonal):
    p,q,r=seed;Q0=p*q*r
    ps=PRIMES[:2*h];Q=Q0*prod(ps)
    u,v,w=Q//p,4*Q//q,8*Q//r
    N=(5*r,5*(q+4*p));M=(-N[1],N[0]) if orthogonal else (3*r-4*(q+4*p),4*r+3*(q+4*p))
    L=N[0]**2+N[1]**2; assert L==M[0]**2+M[1]**2 and all(gcd(L,s)==1 for s in ps)
    C=Q0*L
    smax=max(sum((F(1,s) for s in ps[:h]),F(0)),sum((F(1,s) for s in ps[h:]),F(0)))
    # C^2 * (4 |alpha| S + S^2) < 1, uniformly over base displacements.
    alphabound=(F(1,p)+F(4,q)+F(8,r))*(abs(N[0])+abs(N[1]))/L
    assert smax < F(1,2) and C*C*(4*alphabound*smax+smax*smax)<1
    words=list(product((0,1),repeat=3+2*h));n=len(words)
    def point(a,c):
        j,k,l,*t=a
        x=sum(b*(Q//s) for b,s in zip(t[:h],ps[:h]));y=sum(b*(Q//s) for b,s in zip(t[h:],ps[h:]))
        X=x*N[0]+y*M[0];Y=x*N[1]+y*M[1]
        if not c:return (j*u+k*v+X,j*u+(1-k)*v+l*w+Y)
        return ((1-j)*u+k*v+X,j*u+k*v+l*w+Y)
    A=[point(a,0) for a in words];B=[point(b,1) for b in words];assert len(set(A+B))==2*n
    D=Counter(); minpin=n;maxpin=0;pinchecks=0
    for a,aw in zip(A,words):
        pin=Counter();samebase={}
        for b,bw in zip(B,words):
            d=(a[0]-b[0])**2+(a[1]-b[1])**2;D[d]+=1;pin[d]+=1
            if orthogonal:
                z=samebase.setdefault(bw[:3],set());assert d not in z;z.add(d);pinchecks+=1
        minpin=min(minpin,len(pin));maxpin=max(maxpin,max(pin.values()))
    # Exact symbolic count per direction-support graph.
    W={(a[0]*u+b[0]*v,a[1]*u+b[1]*v+t*w) for a,b,t in product([(1,0),(-1,0),(0,1),(0,-1)],[(1,0),(-1,0),(0,1),(0,-1)],[-1,0,1])}
    K0=len({x*x+y*y for x,y in W});R=lambda Z:len({(x*x+y*y,x*Z[0]+y*Z[1]) for x,y in W})
    # For orthogonal directions, sign-canonical base projections have union W U reflection(W).
    P={(x*N[0]+y*N[1],x*M[0]+y*M[1]) for x,y in W}
    union=len(P|{(a,-b) for a,b in P});z=(3**h-1)//2
    expected=K0+(R(N)+R(M))*z+(union if orthogonal else 2*len(W))*z*z
    assert len(D)==expected
    return dict(seed=seed,h=h,orthogonal=orthogonal,n=n,K=len(D),expected=expected,minpin=minpin,maxpin=maxpin,maxglobal=max(D.values()),pinchecks=pinchecks,base_norms=K0,RN=R(N),RM=R(M),base_union=union,gcd=str(gcd(*D)),subperiod=max(x*x+y*y for x,y in A+B)<Q*Q)

if __name__=='__main__':print(json.dumps([run(s,h,o) for s in SEEDS for h in (1,2,3) for o in (True,False)],indent=2))
