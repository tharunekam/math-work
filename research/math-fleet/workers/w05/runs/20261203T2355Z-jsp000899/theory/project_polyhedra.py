"""Search stereographic projections of spherical seeds defined over Q(sqrt(5)).

Integers in Z[phi] are (a,b) for a+b*phi, with phi^2=phi+1.
"""
from itertools import combinations,product
from math import gcd
import json

Z=(0,0);I=(1,0);P=(0,1);M=(-1,1)

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c+b*d,a*d+b*c+b*d)
def conj(x):return (x[0]+x[1],-x[1])
def scal(k,x):return (k*x[0],k*x[1])
def dot(u,v):
    a,b=0,0
    for x,y in zip(u,v):
        c,d=mul(x,y);a+=c;b+=d
    return a,b
def minus(u,v):return tuple(sub(x,y) for x,y in zip(u,v))
def dist(u,v):
    w=minus(u,v)
    return dot(w,w)
def canon(v):
    t=next((a for a in v if a!=Z),None)
    if t is None:return v
    w=tuple(mul(a,conj(t)) for a in v)
    g=gcd(*(j for a in w for j in a))
    if mul(t,conj(t))[0]<0:g=-g
    return tuple((a//g,b//g) for a,b in w)
def cycled(v):
    for i in range(3):yield v[i:]+v[:i]
def signed(v):
    for s in product((-1,1),repeat=3):yield tuple(scal(a,t) for a,t in zip(s,v))
def from_seed(seed):
    return {q for v in cycled(seed) for q in signed(v)}
def dodeca():
    return set(signed((I,I,I)))|from_seed((Z,M,P))
def icosa():
    return from_seed((Z,I,P))
def icosidodeca():
    seed=list(icosa())
    return {tuple(add(x,y) for x,y in zip(v,w)) for v,w in combinations(seed,2) if dist(v,w)==(4,0)}
def truncated_octa():
    return from_seed((Z,I,(2,0)))|from_seed((Z,(2,0),I))
def wedge(a,b):
    return tuple(sub(mul(a[i],b[j]),mul(b[i],a[j])) for i,j in combinations(range(4),2))
def triple(a,w):
    def det(i,j,k):
        return add(sub(mul(a[i],W[j,k]),mul(a[j],W[i,k])),mul(a[k],W[i,j]))
    W=dict(zip(combinations(range(4),2),w))
    return tuple(det(i,j,k) for i,j,k in combinations(range(4),3))
def dual(v):
    a,b,c,d=v
    return d,neg(c),b,neg(a)
def maxclique(neighbors):
    best=()
    def expand(candidates,clique):
        nonlocal best
        if len(clique)>len(best):best=clique
        while candidates and len(clique)+candidates.bit_count()>len(best):
            v=candidates & -candidates;candidates^=v;i=v.bit_length()-1
            expand(candidates & neighbors[i],clique+(i,))
    expand((1<<len(neighbors))-1,())
    return best
def all_forms(seed,ds):
    # Use a common rational denominator at every pin.
    from math import lcm
    common=lcm(*(abs(mul(d,conj(d))[0]) for d in ds))
    radius=dot(seed[0],seed[0])
    return [[tuple(mul(t,mul(conj(d),(common//mul(d,conj(d))[0],0))) for t in (radius,)+tuple(map(neg,b))) for b in seed if b!=a for d in [dist(a,b)]] for a in seed]
def reps(vs,key,t):
    seen=set();out=[]
    for v in vs:
        k=key(v)
        if k not in seen:
            out.append(v);seen.add(k)
            if len(out)==t:break
    return out
def normals(vs):
    return {canon(minus(f,g)) for f,g in combinations(vs,2)}
def iszero(v):return all(a==Z for a in v)
def run(name,vertices):
    seed=sorted(vertices);n=len(seed);s=n//2-1;t=s+1
    assert len({dot(v,v) for v in seed})==1
    radius=dot(seed[0],seed[0]);lifts=[(I,)+v for v in seed]
    ds={dist(v,w) for v,w in combinations(seed,2)}
    forms=all_forms(seed,ds)
    forbidden={canon(dual(triple(c,wedge(a,b)))) for a,b,c in combinations(lifts,3)}
    assert not any(map(iszero,forbidden))
    pin=forms[0]
    N=[sum(1<<j for j,g in enumerate(pin) if j!=i and canon(minus(f,g)) in forbidden) for i,f in enumerate(pin)]
    C=maxclique(N)
    out={'name':name,'n':n,'budget':s,'seed':seed,'first_pin_clique':C,'forbidden_planes':len(forbidden),'source_lengths':len(ds)}
    if len(C)>=t:return {**out,'settled_by_clique':True}
    first=[pin[i] for i in C]
    first+=(list(f for f in pin if f not in first))[:t-len(C)]
    H=normals(first)
    rank1=[];W2=set();points=set();rank2=[]
    for h in H-forbidden:
        for F in forms:
            rr=reps(F,lambda v:wedge(v,h),t)
            if len(rr)==t:break
        else:
            rank1.append(h);continue
        W2.update(canon(wedge(h,k)) for k in normals(rr) if k not in forbidden)
    for W in W2:
        for F in forms:
            rr=reps(F,lambda v:triple(v,W),t)
            if len(rr)==t:break
        else:
            rank2.append(W);continue
        keys=[triple(v,W) for v in rr]
        for a,b in combinations(keys,2):
            h=dual(minus(a,b))
            if h[0]==Z or dot(h[1:],h[1:])!=mul(radius,mul(h[0],h[0])):continue
            points.add(canon(h))
    bad=[];admissible=0;min_count=None
    for q in points:
        if any(dot(q,f)==Z for f in forbidden):continue
        admissible+=1
        U=[sub(mul(q[0],radius),dot(q[1:],v)) for v in seed]
        assert all(d!=Z for d in U)
        lens={canon((dist(v,w),mul(U[i],U[j]))) for (i,v),(j,w) in combinations(enumerate(seed),2)}
        min_count=len(lens) if min_count is None else min(min_count,len(lens))
        if len(lens)<=s:bad.append((q,len(lens)))
    return {**out,'first_planes':len(H),'first_allowed':len(H-forbidden),'rank_two_spaces':len(W2),'unresolved_rank_one':rank1,'unresolved_rank_two':rank2,'K_candidates_on_sphere':len(points),'general_position_candidates':admissible,'minimum_palette_candidate':min_count,'counterexamples':bad}

if __name__=='__main__':
    for name,make in [('dodecahedron',dodeca),('icosidodecahedron',icosidodeca),('truncated_octahedron',truncated_octa)]:
        print(json.dumps(run(name,make()),sort_keys=True),flush=True)
