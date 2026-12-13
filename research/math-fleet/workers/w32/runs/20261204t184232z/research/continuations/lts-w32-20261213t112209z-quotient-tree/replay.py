"""Independent Python complete edge and actual residue-tree replay (research only)."""
from collections import Counter, defaultdict
from math import gcd, isqrt
import json

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]**2+a[1]**2
def divide_h(z,g):
    a,b=mul(z,g); p=norm(g)
    assert a%p==b%p==0
    return a//p,b//p

def tree(points,gs):
    hist=[dict(nodes=0,maxBranch=0,full=0) for _ in gs]
    def go(X,d):
        if d==len(gs): return (0,0,len(X))
        g=gs[d]; p=norm(g); bins=defaultdict(list)
        for z in X:
            r=(z[0]+g[0]*z[1])%p
            bins[r].append(divide_h(sub(z,(r,0)),g))
        h=hist[d]; h['nodes']+=1; h['maxBranch']=max(h['maxBranch'],len(bins)); h['full']+=len(bins)==p
        children=[go(v,d+1) for v in bins.values()]
        return (int(len(bins)==p)+max(v[0] for v in children),int(len(bins)>8)+max(v[1] for v in children),max(v[2] for v in children))
    bad,wide,leaf=go(points,0)
    return dict(bad=bad,wide=wide,maxLeaf=leaf,nodes=sum(h['nodes'] for h in hist),full=sum(h['full'] for h in hist),maxBranch=max(h['maxBranch'] for h in hist),hist=hist)

def make(as_,mode):
    gs=[(a,1) for a in as_]; k=len(gs); W=[]
    # Independent direct product construction of each weight (not successive division).
    for j in range(k+1):
        w=(1,0)
        for l,g in enumerate(gs): w=mul(w,g if l<j else (g[0],-g[1]))
        W.append(w)
    X={(0,0)}
    for j in range(k):
        C=[(0,0),(1,0),(0,1),(1,1)]
        if j and mode!='square':
            g=gs[j-1]; h=(g[0],-g[1]); v=(0,1) if mode=='delayed-i' else (1,0)
            if j>=2 and mode=='buffered':
                p=norm(gs[j-2]); t=(2*pow((gs[j-2][0]+g[0])%p,-1,p))%p
                if 2*t>p:t-=p
                v=(t,0)
            hv=mul(h,v); C=[(0,0),(1,0),hv,add((1,0),hv)]
        X={add(x,mul(c,W[j])) for x in X for c in C}
    A=sorted(X); B=[add(x,W[k]) for x in A]; assert set(A).isdisjoint(B)
    return A,B,gs

def pin_stats(hs):
    return dict(minLabels=min(map(len,hs)),maxLabels=max(map(len,hs)),maxFiber=max(max(h.values()) for h in hs),collisionPairs=sum(m*(m-1)//2 for h in hs for m in h.values()))

def case(as_,mode):
    A,B,gs=make(as_,mode); n=len(A); P=1
    for g in gs:P*=norm(g)
    # Compute complete scalar spectrum from independent vector multiplicities;
    # each pinned histogram is computed separately in both color directions.
    V=Counter(sub(a,b) for a in A for b in B); H=Counter()
    for d,m in V.items():H[norm(d)]+=m
    ha=[Counter(norm(sub(a,b)) for b in B) for a in A]
    hb=[Counter(norm(sub(a,b)) for a in A) for b in B]
    assert sum(H.values())==n*n
    for hs in (ha,hb):
        s=Counter()
        for h in hs:s.update(h)
        assert s==H
    G=0; digest=0
    for z in sorted(H):G=gcd(G,z);digest=(digest*1000003+z+H[z])%2305843009213693951
    side=isqrt(2*n-1)+1; l=[];m=[]
    for x in range(side):
        for y in range(side):(m if (x+y)%2 else l).append((x,y))
    control={norm(sub(a,b)) for a in l[:n] for b in m[:n]}
    R2=max(map(norm,A+B))
    return dict(as_=as_,mode=mode,raw=4**len(gs),n=n,edges=n*n,K=len(H),V=len(V),gcd=str(G),P=str(P),R2=str(R2),subperiod=R2<P*P,pinsA=pin_stats(ha),pinsB=pin_stats(hb),treeA=tree(A,gs[::-1]),treeB=tree(B,gs[::-1]),checkerboard=len(control),hash=str(digest))

if __name__=='__main__':
    cases=[]
    for as_ in [[2,2,2],[2,2,2,2],[2,2,2,2,2],[4,4,4,4],[4,4,4,4,4],[2,4,10,54],[2,2,4,10,54]]:
        for mode in ('square','delayed','delayed-i','buffered'):
            z=case(as_,mode);z['as']=z.pop('as_');cases.append(z)
    print(json.dumps(cases,separators=(',',':'),sort_keys=True))
