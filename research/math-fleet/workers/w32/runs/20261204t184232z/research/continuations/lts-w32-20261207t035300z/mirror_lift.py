"""Exact reflection-symmetric complete-cover lifts: sharp two-direction fibers."""
from short_lift import primes,root,add,sub,scale,norm,rnd
from collections import Counter
from math import gcd,log
from itertools import product
import json

def direction(d):
    g=gcd(*d); a,b=(x//g for x in d)
    if b<0 or (b==0 and a<0):a,b=-a,-b
    return a,b

def sw(d):return direction((d[1],d[0]))

def gauss(P,lam):
    u,v=(1,lam),(0,P);steps=0
    while True:
        if norm(v)<norm(u):u,v=v,u
        d=norm(u);c=sum(a*b for a,b in zip(u,v));q=rnd(c,d)
        v=sub(v,scale(u,q));steps+=1
        if norm(v)>=d:break
    assert abs(u[0]*v[1]-u[1]*v[0])==P
    assert 4*norm(u)*norm(v)<=  6*P*P # weaker integer bound (actual <= 4/3 P²)
    assert 3*norm(u)*norm(v)<=4*P*P
    return u,v,steps

def solve(s,dense=False):
    A=[(x,y) for x,y in product(range(s),repeat=2) if (x+y)%2==0]
    B=[(x,y) for x,y in product(range(s),repeat=2) if (x+y)%2==1]
    n=len(A);assert len(B)==n
    D={sub(b,a) for a,b in product(A,B)}
    dirs={direction(d) for d in D};T=len(dirs)
    assert all(sw(d) in dirs and sw(d)!=d for d in dirs)
    pairs=sorted({tuple(sorted((d,sw(d)))) for d in dirs});m=len(pairs)
    assert 2*m==T
    D2=max(map(norm,dirs));C=max(abs(x) for d in D for x in d)
    detmax=max(abs(a*d-b*c) for a,b in dirs for c,d in dirs)
    R=max(1009,10*D2,80*T,2*C,2*detmax)
    blocks=[primes(R,2*R) if dense else primes(R,count=m),primes(4*R,count=m),primes(max(1000000,8*R),count=m)]
    assert all(len(bl)>=m for bl in blocks)
    P=1;lam=0;records=[]
    for bl in blocks:
        for i,p in enumerate(bl):
            t=root(p);r,s0=pairs[i%m];a,b=r
            assert p>max(D2,C,detmax)
            l=-(a+t*b)*pow((b+t*a)%p,-1,p)%p
            lam+=P*((l-lam)*pow(P,-1,p)%p);P*=p
            records.append((p,t,r,s0))
    assert 8*sum(P//p for p,_,_,_ in records)<P
    u,v,steps=gauss(P,lam)
    assert 2*norm(u)*D2>=max(p for p,_,_,_ in records)
    for k in range(4*len(records)+2):
        a,b=add(u,scale(v,k))
        if (a+b)%2 and gcd(a,b)==1:break
    else:raise AssertionError('avoidance failed')
    assert a*a!=b*b
    for p,t,r,s0 in records:
        assert (a*a-b*b)%p!=0
        for d,e in [(r,t),(s0,-t)]:
            x,y=d;assert (a*x+b*y+e*(b*x+a*y))%p==0
    def f(p):return (a*p[0]+b*p[1],b*p[0]+a*p[1])
    AA,BB=list(map(f,A)),list(map(f,B));assert len(set(AA+BB))==2*n
    h=Counter(norm(sub(y,x)) for x,y in product(AA,BB));assert gcd(*h)==1 and min(h)>0
    for bl in blocks:assert all(any(q%p==0 for p in bl) for q in h)
    # Enumerate original signed differences independently; metric depends only
    # on x²+y² and xy.  The determinant/direction theorem supplies no counts.
    h2=Counter();fibers={};orbits=set()
    for x,y in D:
        q=(a*a+b*b)*(x*x+y*y)+4*a*b*x*y
        count=sum((u+x,v+y) in set(B) for u,v in A)
        h2[q]+=count;fibers.setdefault(q,set()).add(direction((x,y)))
        orbits.add(min((x,y),(-x,-y),(y,x),(-y,-x)))
    assert h==h2 and len(h)==len(orbits)==s*(s-1)//2
    assert max(map(len,fibers.values()))==2
    height=max(abs(x) for pt in AA+BB for x in pt)
    power=max(0,len(str(P))-len(str(height))-1);assert height*10**power<P
    return dict(s=s,n=n,mode='dense' if dense else 'minimal',directions=T,minimum_block_budget=m,blocks=[len(bl) for bl in blocks],P_digits=len(str(P)),height_digits=len(str(height)),sparsity_power=power,actual_K=len(h),cross_pairs=n*n,coverage_pair_blocks=3*n*n,primitive=True,max_direction_fiber=2,k=k,reduction_steps=steps,weighted_mass=sum(log(p)/p for p,_,_,_ in records),a=str(a),b=str(b),period=str(P),blocks_primes=blocks)

if __name__=='__main__':
    results=[solve(s,dense) for s in (4,6,8,12) for dense in (False,True) if not(dense and s==12)]
    print(json.dumps(results,indent=2))
