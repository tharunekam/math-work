"""Independent integer replay of transport palettes; arbitrary-triangle circle embedding."""
from collections import defaultdict, Counter
from itertools import product, combinations
from math import gcd, isqrt, prod
import json

BLOCKS = ((5,13,17,29,37,41,53),(1009,1013,1021))
PS = sum(BLOCKS, ())
Q = prod(PS)

def norm(a): return sum(x*x for x in a)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dist(a,b): return norm(sub(a,b))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def split(p):
    return next((i,isqrt(p-i*i)) for i in range(1,isqrt(p)+1) if i*i+isqrt(p-i*i)**2==p)

def ideal(full,flips):
    z=(1,0)
    for p in PS:
        f=(p,0) if p in full else split(p)
        z=mul(z,conj(f) if p in flips else f)
    return z

def make(m,mode):
    used=set(); out=[]
    reference=ideal(set(BLOCKS[1]) if mode=='shielded' else set(),set())
    for color in (0,1):
        targets=[(3*x,3*y) for x,y in product(range(-m,m),repeat=2) if (x+y)%2==color]
        n=len(targets); mask=[]
        for i,cell in enumerate(targets):
            full=set(BLOCKS[1]) if color==0 and mode=='shielded' else set()
            if full: full-={p for j,p in enumerate(BLOCKS[1]) if i==j*n//len(BLOCKS[1])}
            flip={p for j,p in enumerate(PS) if i==j*n//len(PS)} if color==1 and mode!='aligned' else set()
            z=prod(full); alpha=ideal(full,flip); target=mul(reference,cell)
            x,y=(a//norm(alpha) for a in mul(target,conj(alpha)))
            candidates=[mul(alpha,(x+i,y+j)) for i,j in product(range(-6,8),repeat=2)]
            a=min((a for a in candidates if a not in used and norm(a)%2==color and gcd(Q,*a)==z),key=lambda a:(dist(a,target),a))
            used.add(a); mask.append(a)
        out.append(mask)
    return out

def summarize(A,B,q,blocks=()):
    n=len(A); assert len(B)==n and len(set(A+B))==2*n and all(norm(a)%q==0 for a in A+B)
    D=[max(dist(a,b) for a,b in combinations(C,2)) for C in (A,B)]
    pal=Counter(dist(a,b) for a in A for b in B)
    assert min(pal)>0 and all(any(k%p==0 for p in bl) for k in pal for bl in blocks)
    counts=Counter(); max_f=0; min_pin=n
    for side,C,O in ((0,A,B),(1,B,A)):
        for a in C:
            rows=defaultdict(list)
            for b in O: rows[dist(a,b)].append(b)
            min_pin=min(min_pin,len(rows)); Z=gcd(q,*a)
            for k,f in rows.items():
                r=len(f); max_f=max(max_f,r); counts['ordered']+=r*(r-1)
                e=q//gcd(q,k); L=2*q*e//Z
                if r>1 and e>1: counts['nontrivRepeat']+=1
                if r<3: continue
                # Work in original coordinates, no Gaussian factor or angular sorting.
                # The three original chord norms and determinant all scale by L.
                u,v=sub(f[1],f[0]),sub(f[2],f[0]); d=u[0]*v[1]-u[1]*v[0]
                aa,bb,cc=norm(u),norm(v),dist(u,v)
                assert d and d%L==aa%L==bb%L==cc%L==0
                w=(aa*v[1]-bb*u[1],u[0]*bb-v[0]*aa)
                assert norm(w)==aa*bb*cc and norm(w)%L**3==0
                # Check radius and injectivity by original-coordinate embedding.
                image={(2*d*x-w[0],2*d*y-w[1]) for x,y in (sub(b,f[0]) for b in f)}
                assert len(image)==r and all(norm(v)==norm(w) for v in image)
                M=norm(w)//L**3
                assert M*L**3<=D[1-side]**3
                # A separate, elementary brute count for small normalized radii,
                # before the optional common gcd reduction.
                if M<=10000:
                    num=0
                    for x in range(-isqrt(M),isqrt(M)+1):
                        y=isqrt(M-x*x)
                        if y*y==M-x*x: num+=1 if y==0 else 2
                    assert r<=num; counts['bruteR2']+=1
                counts['triangles']+=1; counts['embedded']+=r
                if e>1: counts['nontrivTriangles']+=1
    return dict(n=n,K=len(pal),gcd=str(gcd(*pal)),diam=list(map(str,D)),maxNorm=str(max(map(norm,A+B))),minPin=min_pin,maxFiber=max_f,**{k:counts[k] for k in ('ordered','nontrivRepeat','triangles','embedded','nontrivTriangles','bruteR2')})

def main():
    results=[dict(m=m,mode=mode,**summarize(*make(m,mode),Q,BLOCKS)) for m in (6,10,16) for mode in ('aligned','rare-flips','shielded')]
    stress=[]
    for q in (5,65,1105):
        C=sorted((z for z in product(range(-90,91),repeat=2) if norm(z)<=8100 and norm(z)%q==0),key=lambda z:(norm(z),z))
        A,B=([z for z in C if norm(z)%2==k] for k in (0,1)); n=min(len(A),len(B),220)
        stress.append(dict(q=q,**summarize(A[:n],B[:n],q)))
    return dict(blocks=BLOCKS,q=str(Q),shield=str(prod(BLOCKS[1])),results=results,stress=stress)

if __name__=='__main__': print(json.dumps(main(),indent=2))
