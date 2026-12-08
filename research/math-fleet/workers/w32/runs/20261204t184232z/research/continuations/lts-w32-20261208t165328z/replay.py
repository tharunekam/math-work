"""Exact norm-mask parity experiment and collision triple audit."""
from math import gcd, isqrt, prod
from itertools import product, combinations
from collections import Counter, defaultdict
import json

def mul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def norm(z): return z[0]**2+z[1]**2
def sub(z,w): return z[0]-w[0],z[1]-w[1]
def split(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p:return a,b
    raise ValueError(p)
def orbit(z):
    x,y=z; return ((x,y),(-y,x),(-x,-y),(y,-x))
def canonical(z): return min(orbit(z))
def masks(blocks,T):
    ps=sum(blocks,[]); q=prod(ps)
    bases=[]
    for flips in product(*[range(len(b)) for b in blocks]):
        z=(1,0)
        for block,f in zip(blocks,flips):
            for i,p in enumerate(block):
                x,y=split(p); z=mul(z,(x,-y if i==f else y))
        assert norm(z)==q; bases.append(z)
    shells=[set(),set()]
    r=isqrt(T)
    for z in bases:
        for x in range(-r,r+1):
            for y in range(-r,r+1):
                v=x*x+y*y
                if 0<v<=T: shells[v%2].add(canonical(mul(z,(x,y))))
    n=min(map(len,shells))
    colors=[]
    for shell in shells:
        reps=sorted(shell,key=lambda z:(norm(z),z))[:n]
        colors.append(sorted(p for z in reps for p in orbit(z)))
    return q,ps,colors

def run(blocks,T):
    q,ps,(A,B)=masks(blocks,T); n=len(A); assert n==len(B)==len(set(A))==len(set(B)) and not set(A)&set(B)
    assert all(0<norm(z)<=q*T and norm(z)%q==0 for z in A+B)
    D=set(); gD=0
    for a in A:
        for b in B:
            d=norm(sub(a,b)); D.add(d);gD=gcd(gD,d)
            assert all(any(d%p==0 for p in block) for block in blocks)
    collisions=0; far_edges=0; maxfiber=0; minrow=n; maxratio=(0,1); max_conflict=1; nontrivial=0; full=0
    # Independent audit uses actual Gaussian line membership via determinants,
    # then checks the rational normal-vector factorization for every collision.
    for X,Y in [(A,B),(B,A)]:
        for a in X:
            U=norm(a)//q; rows=defaultdict(list)
            for b in Y:rows[norm(sub(a,b))].append(b)
            minrow=min(minrow,len(rows));maxfiber=max(maxfiber,max(map(len,rows.values())))
            for bs in rows.values():
                for b in bs:
                    # two nonzero isotropic points share a line iff det=0.
                    C=prod(p for p in ps if (a[0]*b[1]-a[1]*b[0])%p)
                    if C>4*T*U*U:
                        far_edges+=1;assert len(bs)==1
                for b,c in combinations(bs,2):
                    collisions+=1
                    dx,dy=sub(b,c); g=gcd(abs(dx),abs(dy)); d=(dx//g,dy//g); M=norm(d)
                    h=a[0]*d[0]+a[1]*d[1]
                    assert 2*g*h==norm(b)-norm(c)
                    E=prod(p for p in ps if M%p==0 and h%p==0)
                    F=prod(p for p in ps if M%p!=0 and h%p==0)
                    Q=q//E; V=norm(b)//q; W=norm(c)//q
                    assert U%F==0 and (g*E*F)%q==0 and M%E==0
                    assert g*g*M<=4*q*T and Q<=4*T*U*U
                    for p in ps:
                        if E%p==0:
                            assert all((z[0]*d[1]-z[1]*d[0])%p==0 for z in (a,b,c))
                    C=prod(p for p in ps if any((z[0]*w[1]-z[1]*w[0])%p for z,w in [(a,b),(a,c),(b,c)]))
                    assert Q%C==0
                    max_conflict=max(max_conflict,C)
                    den=4*T*U*U
                    if Q*maxratio[1]>maxratio[0]*den:maxratio=(Q,den)
                    nontrivial+=Q>1;full+=F>1
    return dict(blocks=blocks,T=T,q=q,n=n,K=len(D),gcd=gD,mixed_pairs=n*n,collisions_both_colors=collisions,far_edges_both_colors=far_edges,minrow=minrow,maxfiber=maxfiber,max_conflict=max_conflict,maximum_Q_over_4TU2=maxratio,nontrivial_Q=nontrivial,nontrivial_F=full)
if __name__=='__main__':
    cases=[([[5,13,17],[101,109,113]],t) for t in (12,28,64)]+[([[5,13,17],[101,109,113],[1009,1013,1021]],t) for t in (8,16)]
    out=[]
    for b,t in cases:
        r=run(b,t);out.append(r);print(json.dumps(r),flush=True)
    with open('python-receipt.json','w') as f:json.dump(out,f,indent=2)
