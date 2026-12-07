"""Exact Gaussian two-column CRT lift and complete cross-distance audit."""
from math import gcd,isqrt,log
from fractions import Fraction
from itertools import product
import json

def primes(start,limit=None,count=None):
    out=[]
    p=start+(1-start)%4
    while limit is None or p<limit:
        if p>2 and all(p%d for d in range(3,isqrt(p)+1,2)):
            out.append(p)
            if count is not None and len(out)==count: break
        p+=4
    return out

def root(p):
    for a in range(2,p):
        r=pow(a,(p-1)//4,p)
        if r*r%p==p-1:return r
    raise AssertionError('not split prime')

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def norm(a):return a[0]**2+a[1]**2
def scale(a,k):return(a[0]*k,a[1]*k)
def inner(u,v):return add(mul(conj(u[0]),v[0]),mul(conj(u[1]),v[1]))
def vn(u):return sum(map(norm,u))
def rnd(a,b):return (1 if a>=0 else -1)*((2*abs(a)+b)//(2*b))
def reduce_basis(P,lam):
    u,v=((1,0),lam),((0,0),(P,0))
    steps=0
    while True:
        if vn(u)>vn(v):u,v=v,u
        d=vn(u); t=inner(u,v);q=tuple(rnd(a,d) for a in t)
        v=tuple(sub(a,mul(q,b)) for a,b in zip(v,u));steps+=1
        if vn(v)>=d:break
    assert norm(sub(mul(u[0],v[1]),mul(u[1],v[0])))==P*P
    assert norm(inner(u,v))*2<=vn(u)**2
    assert vn(u)*vn(v)<=2*P*P
    return u,v,steps

def mask(s,shape):
    A=[(x,y) for x,y in product(range(s),repeat=2) if shape=='slab' or x+y<s]
    B=[(x,y+s) for x,y in A]
    return A,B

def direction(d):
    g=gcd(*d);return tuple(a//g for a in d)

def transform(pt,z,w):return add(scale(z,pt[0]),scale(w,pt[1]))

def solve(s,shape,mode):
    A,B=mask(s,shape);n=len(A)
    D={sub(b,a) for a,b in product(A,B)}
    assert {(0,1),(1,1),(1,2)}<=D
    dirs=sorted({direction(d) for d in D},key=lambda d:Fraction(*d))
    T=len(dirs); assert T>=5 and all(b>0 for a,b in dirs)
    D2=max(map(norm,dirs)); C=max(abs(a) for d in D for a in d)
    detmax=max(abs(a*d-b*c) for a,b in dirs for c,d in dirs)
    # Actual directions remain distinct modulo every selected prime.
    R=max(1009,10*D2,80*T,2*C,2*detmax)
    m=(T+1)//2
    pairs0=[(i,i+1) for i in range(0,T-1,2)]
    pairs1=[(i,i+1) for i in range(1,T-1,2)]
    if T%2:pairs0.append((T-1,0));pairs1.append((0,2))
    else:pairs1.append((T-1,0))
    assert len(pairs0)==len(pairs1)==m
    assert not ({tuple(sorted(x)) for x in pairs0}&{tuple(sorted(x)) for x in pairs1})
    blocks=[primes(R,2*R) if mode=='dense' else primes(R,count=m),primes(4*R,count=m),primes(max(1000000,8*R),count=m)]
    assert all(len(bl)>=m for bl in blocks)
    assert all(max(a)<min(b) for a,b in zip(blocks,blocks[1:]))
    P=1;lam=(0,0);records=[]
    for j,bl in enumerate(blocks):
        pairs=pairs0 if j%2==0 or mode=='repeat' else pairs1
        rec=[]
        for i,p in enumerate(bl):
            assert p>max(C,detmax)
            t=root(p);r,s0=[dirs[k] for k in pairs[i%m]]
            lplus=-r[0]*pow(r[1],-1,p)%p;lminus=-s0[0]*pow(s0[1],-1,p)%p
            xy=((lplus+lminus)*pow(2,-1,p)%p,(lplus-lminus)*pow(2*t,-1,p)%p)
            inv=pow(P,-1,p);lam=tuple(a+P*((b-a)*inv%p) for a,b in zip(lam,xy));P*=p
            rec.append((p,t,r,s0))
        records.append(rec)
    flat=[r for rec in records for r in rec];bcount=len(flat)
    assert 8*sum(P//r[0] for r in flat)<P
    u,v,steps=reduce_basis(P,lam)
    assert vn(u)*D2>=max(p for p,_,_,_ in flat)
    for k in range(4*bcount+1):
        z,w=tuple(add(a,scale(b,k)) for a,b in zip(u,v))
        if all((z[0]+t*z[1])%p and (z[0]-t*z[1])%p for p,t,_,_ in flat):break
    else:raise AssertionError('avoidance failed')
    det=z[0]*w[1]-z[1]*w[0];assert det!=0
    for p,t,r,s0 in flat:
        assert det%p!=0
        assert (r[0]*(z[0]+t*z[1])+r[1]*(w[0]+t*w[1]))%p==0
        assert (s0[0]*(z[0]-t*z[1])+s0[1]*(w[0]-t*w[1]))%p==0
    AA=[transform(a,z,w) for a in A];BB=[transform(b,z,w) for b in B]
    assert len(set(AA+BB))==2*n
    from collections import Counter
    h=Counter(norm(sub(b,a)) for a,b in product(AA,BB))
    assert min(h)>0 and gcd(*h)==1 and sum(h.values())==n*n
    covered=0
    for bl in blocks:
        assert all(any(q%p==0 for p in bl) for q in h)
        covered+=sum(h.values())
    # Separate coordinate-quadratic audit: enumerate actual original differences
    # and use the Gram polynomial, not transformed point subtraction.
    Q=(norm(z),z[0]*w[0]+z[1]*w[1],norm(w))
    dcount=Counter(sub(b,a) for a in A for b in B)
    h2=Counter(); fibers={}
    for (a,b),mult in dcount.items():
        q=Q[0]*a*a+2*Q[1]*a*b+Q[2]*b*b
        h2[q]+=mult;fibers.setdefault(q,set()).add(direction((a,b)))
    assert h==h2 and max(map(len,fibers.values()))<=2
    if mode!='repeat':assert len(h)==len(D)
    height=max(abs(x) for pt in AA+BB for x in pt)
    sparsity=max(0,len(str(P))-len(str(height))-1)
    assert height*10**sparsity<P
    return dict(s=s,shape=shape,mode=mode,n=n,directions=T,minimum_block_budget=m,blocks=[len(bl) for bl in blocks],P_digits=len(str(P)),height_digits=len(str(height)),sparsity_power=sparsity,actual_K=len(h),difference_vectors=len(D),cross_pairs=n*n,coverage_pair_blocks=covered,primitive=True,max_direction_fiber=max(map(len,fibers.values())),k=k,reduction_steps=steps,weighted_mass=sum(log(p)/p for p,_,_,_ in flat),z=[str(x) for x in z],w=[str(x) for x in w],period=str(P),blocks_primes=blocks)

if __name__=='__main__':
    results=[solve(s,shape,mode) for s in (3,5,8) for shape in ('slab','triangle') for mode in ('alternate','repeat')]
    results += [solve(s,shape,'dense') for s in (3,5) for shape in ('slab','triangle')]
    print(json.dumps(results,indent=2))
