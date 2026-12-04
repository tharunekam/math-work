"""Genuine component angles and intracomponent cosine coordinates of a forest."""
from collections import defaultdict,Counter
from itertools import combinations
from thirteen_forest_shapes import forest_shapes

N=13
def endpoints(i,t):return tuple(sorted((i,(i+t)%N)))
def chord(u,v):
    d=(v-u)%N
    return (u,d) if d<=6 else (v,N-d)
def graph(J,K):
    edges={endpoints(i,6) for i in range(N) if (i-6)%N not in J}
    edges|={endpoints(i,5) for i in J if i not in K}
    ns=[sorted([v if u==i else u for u,v in edges if i in (u,v)],key=lambda j:(j-i)%N) for i in range(N)]
    for i,n in enumerate(ns):
        assert all((b-a)%N==1 for a,b in zip(n,n[1:]))
    gap_parent={a:i for i,n in enumerate(ns) for a in n[:-1]}
    assert set(range(N))-set(gap_parent)=={(k+j)%N for k in K for j in [-1,5]}
    def arc(c,a,b):
        n=ns[c];i,j=sorted((n.index(a),n.index(b)))
        return tuple(n[i:j])
    A=[];F=[];G=[]
    for i,n in enumerate(ns):
        for u,v in combinations(n,2):A.append((chord(u,v),arc(i,u,v)))
        a=(i-1)%N;b=i
        if a in gap_parent and b in gap_parent:
            M=arc(i,gap_parent[a],gap_parent[b])
            F.append((chord(a,(b+1)%N),a,b,M))
    for a,b in edges:
        for p in ns[a]:
            for q in ns[b]:
                if p==b or q==a:continue
                G.append((chord(p,q),arc(a,b,p),arc(b,a,q)))
    ranks={}
    for i in range(N):
        for t in range(1,7):
            if t==6:lo=hi=8 if endpoints(i,t) in edges else 7
            else:
                lo=t
                hi=min((8 if (i-j)%N in J and (i-j)%N not in K else 7)-(5-t) for j in range(6-t))
                if any((i-j-6)%N in J for j in range(7-t)):hi=min(hi,t+1)
                if t==5 and all((i+j)%N in gap_parent for j in range(5)):lo=6
                if endpoints(i,t) in edges:lo=hi=8
            assert lo<=hi
            ranks[i,t]=(lo,hi)
    return edges,ns,gap_parent,A,F,G,ranks

def angular_coordinates(J,K,b):
    edges,ns,sites,A,F,G,ranks=graph(J,K)
    locs=sorted(set(b)-{0});n=len(locs);zero=(0,)*n
    def orient(a,c):return 1 if a<c else -1
    adj=defaultdict(list)
    for c,Ns in enumerate(ns):
        for u,v in zip(Ns,Ns[1:]):
            U=tuple(sorted((c,u)));V=tuple(sorted((c,v)))
            s=orient(c,u)*orient(c,v);nu=locs.index(b[u])
            adj[U].append((V,s,nu,1));adj[V].append((U,s,nu,-1))
    directions={}
    for first in sorted(edges):
        if first in directions:continue
        directions[first]=(1,zero);queue=[first]
        for u in queue:
            s,ee=directions[u]
            for v,ss,j,delta in adj[u]:
                if v in directions:continue
                ex=list(ee);ex[j]+=delta
                directions[v]=(s*ss,tuple(ex));queue.append(v)
    assert len(directions)==13-len(K)
    coords={};components={}
    for first in range(13):
        if first in coords:continue
        coords[first]=Counter();components[first]=first;queue=[first]
        for i in queue:
            for j in ns[i]:
                if j in coords:continue
                s,ex=directions[tuple(sorted((i,j)))]
                coords[j]=coords[i].copy();coords[j][ex]+=s*orient(i,j)
                components[j]=first;queue.append(j)
    vals={}
    for i,j in combinations(range(N),2):
        if components[i]!=components[j]:continue
        cc=coords[i].copy();cc.subtract(coords[j]);items=[(a,c) for a,c in cc.items() if c]
        raw=Counter({zero:sum(v*v for a,v in items)})
        for (a,c),(b_,d) in combinations(items,2):
            w=tuple(x-y for x,y in zip(a,b_))
            if next(x for x in w if x)<0:w=tuple(-x for x in w)
            raw[w]+=2*c*d
        vals[chord(i,j)]={k:v for k,v in raw.items() if v}
    return vals

