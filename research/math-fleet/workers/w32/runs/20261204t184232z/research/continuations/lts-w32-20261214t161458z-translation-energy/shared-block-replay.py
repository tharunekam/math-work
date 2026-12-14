from itertools import product
from math import gcd, isqrt, prod

def norm(z):
    x,y=z; return ((2*x-y)**2+3*y*y)//4

def mul(a,b):
    x,y=a; u,v=b; return x*u-y*v,x*v+y*u-y*v

def conj(a): return a[0]-a[1],-a[1]
def plus(a,b): return a[0]+b[0],a[1]+b[1]
def scale(a,k): return a[0]*k,a[1]*k

def factor(p):
    return next(z for z in product(range(1,2*isqrt(p)+3),repeat=2) if norm(z)==p)

def generator(ps):
    z=(1,0)
    for p in ps: z=mul(z,factor(p))
    return z

def replay():
    rows=[]; checks=0
    for p1,p2 in (((13,19),(109,127)),((31,37),(199,211)),((7,13,19,31),(109,127,139)),((19,37,43),(241,271,277))):
        p,q=prod(p1),prod(p2); period=p*q; a,b=generator(p1),generator(p2)
        tags=[(a,b),(a,conj(b)),(conj(a),b),(conj(a),conj(b))]
        roots={r:tuple(i for i in range(r) if (i*i+i+1)%r==0) for r in p1+p2}
        def strict(z,r): return sum((z[0]+s*z[1])%r==0 for s in roots[r])==1
        for t in (3,5,8,10):
            allowed_i=[i for i in range(-12*t,12*t+1) if all(strict(plus(mul(x,y),scale(x,q*i)),r) for x,y in tags for r in p1)]
            allowed_j=[j for j in range(-12*t,12*t+1) if all(strict(plus(mul(x,y),scale(y,p*j)),r) for x,y in tags for r in p2)]
            def select(xs,mode):
                near=sorted(sorted(xs,key=lambda x:(abs(x),x))[:t]); S=set(xs)
                if mode=='nearest': return near
                seq=[(x,d,[x+d*k for k in range(t)]) for d in range(1,13) for x in xs if all(x+d*k in S for k in range(t))]
                return min(seq,key=lambda z:(1000*max(map(abs,z[2]))+sum(map(abs,z[2])),z[1],z[0]))[2] if seq else near
            compact=sorted((z for z in product(range(-2*t,2*t+1),repeat=2) if norm(z)>0 and gcd(norm(z),period)==1),key=lambda z:(norm(z),*z))[:t*t]
            for mode in ('compact','nearest','progression'):
                if mode=='compact':
                    I,J=[],[]; cells=[[mul(mul(x,y),z) for z in compact] for x,y in tags]
                else:
                    I,J=select(allowed_i,mode),select(allowed_j,mode)
                    cells=[[plus(mul(x,y),plus(scale(x,q*i),scale(y,p*j))) for i,j in product(I,J)] for x,y in tags]
                pts=sum(cells,[]); assert len(set(pts))==4*t*t
                assert all(strict(z,r) for z in pts for r in p1+p2)
                L=set(); sizes=[]; vecs=[]
                for h,k,common,other in ((0,1,p,q),(0,2,q,p),(3,1,q,p),(3,2,p,q)):
                    D={(x[0]-y[0],x[1]-y[1]) for x,y in product(cells[h],cells[k])}
                    S=set()
                    for x,y in product(cells[h],cells[k]):
                        l=norm((x[0]-y[0],x[1]-y[1])); assert l>0 and l%common==0 and gcd(l,other)==1
                        checks+=1; S.add(l)
                    assert S==set(map(norm,D)); L.update(S); sizes.append(len(S));vecs.append(len(D))
                    if mode!='compact':
                        X,Y=(I,J) if common==p else (J,I)
                        assert max(Y)-min(Y)<other
                        assert len(D)==len({x-y for x,y in product(X,X)})*len(Y)**2
                        assert len(S)>=len(X)*len(Y)
                if mode!='compact': assert len(L)>=2*t*t
                R2=max(map(norm,pts)); rows.append([p,q,t,mode,len(L),str(R2),gcd(*L),sizes,vecs])
    return {'checks':checks,'rows':rows}

if __name__=='__main__':
    import json
    print(json.dumps(replay(),separators=(',',':')))
