"""Research only: exact integer complete palettes and repeated-pin tests."""
from math import gcd, isqrt, prod
from itertools import product, combinations
from collections import defaultdict
import json

def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def cj(a): return a[0],-a[1]
def N(a): return a[0]*a[0]+a[1]*a[1]
def gp(xs):
    r=(1,0)
    for a in xs: r=mul(r,a)
    return r

def div(a,b):
    x,y=mul(a,cj(b)); n=N(b)
    assert x%n==y%n==0
    return x//n,y//n

def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def split(p):
    assert prime(p)
    for x in range(1,isqrt(p)+1):
        y=isqrt(p-x*x)
        if y>0 and x*x+y*y==p: return x,y
    raise ValueError(p)

def audit(fs,us,vs):
    # fs chooses the pin orientation at each p; vs entries (flipped primes, multiplier).
    ps=list(fs); q=prod(ps); s=gp(fs.values())
    A=[mul(s,u) for u in us]
    B=[mul(gp(cj(fs[p]) if p in word else fs[p] for p in ps),v) for word,v in vs]
    n=len(A); assert len(B)==n and len(set(A+B))==2*n
    pal=set(); seen=defaultdict(list); counts=[0,0,0,0,0]; maxfiber=1
    for a,u in zip(A,us):
        row=defaultdict(list)
        for j,b in enumerate(B):
            d=N(sub(a,b)); pal.add(d); row[d].append(j)
        maxfiber=max(maxfiber,max(map(len,row.values())))
        for ids in row.values():
            for j,k in combinations(ids,2):
                t,v=vs[j]; t1,v1=vs[k]; W=prod(t&t1); D=prod(t^t1)
                w=gp(cj(fs[p]) for p in ps if p in t&t1)
                gamma=gp(fs[p] for p in ps if p not in t|t1)
                z=div(sub(B[j],B[k]),mul(w,gamma)); counts[0]+=1
                for u1 in seen[j,k]:
                    P=gcd(D,gcd(N(u),N(u1))); E=D//P; L=N(sub(u,u1))
                    assert N(z)%E==0
                    div(mul(sub(u,u1),cj(z)),mul(w,w))
                    assert W*W<=2*P*L*(N(v)+N(v1))
                    counts[1]+=1; counts[2]+=t!=t1; counts[3]+=E>1; counts[4]+=P>1
                seen[j,k].append(u)
    return dict(n=n,K=len(pal),gcd=gcd(*pal),pairs=n*n,pin_collision_incidence=counts[0],repeated_pin_pairs=counts[1],cross_word_repeats=counts[2],E_gt_1=counts[3],P_gt_1=counts[4],maxfiber=maxfiber)

def high(p1,p2,blocks):
    ps=[p1,p2]+[p for block in blocks for p in block]; fs={p:split(p) for p in ps}
    W=p1*p2; Q=prod(ps[2:]); T=W//8; us=[]; types=[]
    for p,other in [(p1,p2),(p2,p1)]:
        R=isqrt(T//p)
        for x in range(-R,R+1):
            for y in range(-R,R+1):
                r=(x,y); V=p*N(r)
                if T<=2*V<=2*T and gcd(N(r),Q*p*other)==1:
                    us.append(mul(cj(fs[p]),r)); types.append(p)
    words=[frozenset([p1,p2,*z]) for z in product(*blocks)]
    assert len(us)>=len(words) and len(set(types))==2
    vs=[(words[j%len(words)],cj(u)) for j,u in enumerate(us)]
    r=audit(fs,us,vs); assert r['gcd']==1 and r['repeated_pin_pairs']==0
    diameter2=max(N(sub(u,u1)) for u in us for u1 in us)
    assert W*W>4*T*diameter2 and r['K']*(2*r['n']-1)>=r['n']**2
    # The earlier single-pin common-opposite bound does not force injection:
    # even same-word opposing pairs pass its size threshold, for every pin.
    Wmax=max(prod(t) for t,v in vs); Jmin=min(p1,p2)
    assert Wmax<=2*Jmin*T
    assert all(T<=2*N(u)<=2*T and gcd(N(u),Q)==1 for u in us)
    # Every mixed pair agrees with all but one prime per block.
    assert all(len(t&set(block))==1 for t,v in vs for block in blocks)
    r.update(p1=p1,p2=p2,blocks=blocks,T=T,diameter2=diameter2,type_counts=[types.count(p1),types.count(p2)],word_count=len(words),Wmax=Wmax)
    return r

def witness(w,p,delta):
    W=N(w); q=W*p; fs={W:cj(w),p:delta}
    v1=(-1+w[1],w[0]); v2=(-1-w[1],-w[0]); v2p=mul(delta,div(v2,cj(delta)))
    us=[(1+j*w[0],j*w[1]) for j in [-1,1,2,3]]
    z=1+isqrt(max(N(v1),N(v2p)))
    while gcd(z,q)!=1: z+=1
    vs=[(frozenset([W]),v1),(frozenset([W,p]),v2p),(frozenset([W,p]),(z,0)),(frozenset([W,p]),(-z,0))]
    s=gp(fs.values()); A=[mul(s,u) for u in us]
    B=[mul(gp(cj(fs[a]) if a in t else fs[a] for a in fs),v) for t,v in vs]
    if len(set(A+B))!=8 or gcd(*(N(sub(a,b)) for a in A for b in B))!=1:return None
    assert all(N(sub(a,B[0]))==N(sub(a,B[1])) for a in A)
    r=audit(fs,us,vs); assert r['cross_word_repeats']>=6
    r.update(W=W,w=w,p=p,delta=delta,A=A,B=B)
    return r

def main():
    highs=[high(p1,p2,blocks) for p1,p2,blocks in [(2029,2053,[[5,13],[17,29]]),(20089,10009,[[5,13,17],[29,37,41]]),(5009,10009,[[5,13],[17,29]])]]
    cases=[]
    for W in range(5,5000,4):
        if not prime(W):continue
        w=split(W); v2=(-1-w[1],-w[0]); M=N(v2)
        for p in range(5,M+1,4):
            if p==W or M%p or not prime(p):continue
            pi=split(p)
            for delta in [pi,cj(pi)]:
                v=mul(v2,delta)
                if v[0]%p or v[1]%p:continue
                r=witness(w,p,delta)
                if r:cases.append(r)
    sums={k:sum(r[k] for r in cases) for k in ['pairs','pin_collision_incidence','repeated_pin_pairs','cross_word_repeats','E_gt_1','P_gt_1']}
    return dict(highs=highs,witness_count=len(cases),witness_sums=sums,witness_K_hist={str(k):sum(r['K']==k for r in cases) for k in sorted({r['K'] for r in cases})},first=cases[0],last=cases[-1])

if __name__=='__main__': print(json.dumps(main(),indent=2))
