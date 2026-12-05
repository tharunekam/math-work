"""Certify a weighted tetrahedron-free template by subdividing its weight cone."""
import argparse,itertools,collections,functools,math,json,sys
from pathlib import Path

def enumerate_templates(n):
    pairs=list(itertools.combinations(range(n),2))
    triples=list(itertools.combinations(range(n),3))
    fours=[sum(1<<triples.index(t) for t in itertools.combinations(q,3)) for q in itertools.combinations(range(n),4)]
    # Enumeration includes all relabelings; weights may therefore be sorted.
    for arcs in itertools.product(range(3),repeat=len(pairs)):
        loop={(x,y) if a==1 else (y,x) for a,(x,y) in zip(arcs,pairs) if a}
        possible=sum(1<<i for i,t in enumerate(triples)
                     if all(not all((v,u) in loop for u in t if u!=v) for v in t))
        blocked=[q for q in fours if q&possible==q]
        def maximal(mask,bads):
            if not bads: yield mask;return
            q=bads[0]
            for i in range(len(triples)):
                if q>>i&1:
                    sub=mask&~(1<<i)
                    yield from maximal(sub,[w for w in bads[1:] if w&sub==w])
        choices=set(maximal(possible,blocked))
        for m in sorted(choices):
            if not any(m!=v and (m&v)==m for v in choices):yield arcs,m,loop

def solve(n,loop,mask,max_depth,balanced=False):
    triples=list(itertools.combinations(range(n),3))
    def legal(i,j,k):
        if i==k:return False
        if i==j:return (i,k) in loop
        if j==k:return (j,i) in loop
        return mask>>triples.index((i,j,k))&1
    weight=[[(i,j,k,5-9*legal(*sorted((i,j,k)))) for j in range(n) for k in range(n)] for i in range(n)]
    coords=tuple(itertools.combinations_with_replacement(range(n),3))
    rays=tuple(tuple(int(i<=j) for i in range(n)) for j in range(n))
    @functools.lru_cache(None)
    def tr(u,v,w):
        return sum(z*u[i]*v[j]*w[k] for block in weight for i,j,k,z in block)
    def visit(rays,depth):
        bad=[(tr(rays[i],rays[j],rays[k]),i,j,k) for i,j,k in coords if tr(rays[i],rays[j],rays[k])<0]
        if not bad:return 0
        if depth==max_depth:return None
        _,i,j,k=min(bad)
        if i==k:return None
        p,q=i,k
        if balanced:
            def dist(pq):
                i,j=pq;u,v=rays[i],rays[j];a,b=sum(u),sum(v)
                return sum((x/a-y/b)**2 for x,y in zip(u,v))
            p,q=max(itertools.combinations(range(n),2),key=dist)
        u,v=rays[p],rays[q]
        if balanced:new=tuple(sum(v)*a+sum(u)*b for a,b in zip(u,v))
        else:new=tuple(a+b for a,b in zip(u,v))
        g=math.gcd(*new);new=tuple(x//g for x in new)
        child0=list(rays);child1=list(rays);child0[p]=new;child1[q]=new
        first=visit(tuple(child0),depth+1)
        if first is None:return None
        second=visit(tuple(child1),depth+1)
        if second is None:return None
        return [p,q,int(balanced),first,second]
    return visit(rays,0)

if __name__=='__main__':
    n=int(sys.argv[1]);depth=int(sys.argv[2]);out=[];miss=[];total=0
    for arcs,m,loop in enumerate_templates(n):
        total+=1;tree=solve(n,loop,m,depth)
        if tree is None:tree=solve(n,loop,m,30,balanced=True)
        if tree is None:miss.append([arcs,m])
        else:out.append([arcs,m,tree])
    print(json.dumps({'arity':n,'total':total,'covered':len(out),'missing':len(miss),'first_miss':miss[:8],'subdivided':sum(v[2]!=0 for v in out)}))
    if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps({'n':n,'rows':out,'missing':miss},separators=(',',':')))
