"""Reconstruct tree lengths by directed site traversal, and expand 3-vector determinants."""
from collections import Counter
from itertools import combinations,permutations
from functools import lru_cache
from audit_238_ranks import incidence,chord

def positive(k):return not any(k) or next(j for j in k if j)>0

@lru_cache(None)
def raw_chords(J,K,labels):
    _,adj=incidence(J,K);ranks=sorted(set(labels)-{0});zero=(0,)*len(ranks)
    coordinates={};component={}
    for root in range(13):
        if root in component:continue
        coordinates[root]=Counter();component[root]=root
        queue=[(root,adj[root][0],1,zero)]
        for u,ref,sign,angular in queue:
            fan=adj[u];i=fan.index(ref)
            for j,v in enumerate(fan):
                if v in component:continue
                offset=list(angular)
                for h in range(min(i,j),max(i,j)):
                    offset[ranks.index(labels[fan[h]])]+=1 if j>i else -1
                offset=tuple(offset)
                coords=coordinates[u].copy();coords[offset]+=sign
                coordinates[v]=coords;component[v]=root
                queue.append((v,u,-sign,offset))
    out={}
    for u,v in combinations(range(13),2):
        if component[u]!=component[v]:continue
        delta=coordinates[u].copy();delta.subtract(coordinates[v])
        g=Counter()
        for k,a in delta.items():
            for h,b in delta.items():
                m=tuple(kj-hj for kj,hj in zip(k,h))
                if not positive(m):m=tuple(-t for t in m)
                g[m]+=a*b
        out[chord(u,v)]={k:a for k,a in g.items() if a}
    return out

def plus(a,b,sign=1):
    c=a.copy()
    for k,v in b.items():c[k]+=sign*v
    return c
def times(a,b):
    c=Counter()
    for k,u in a.items():
        if not u:continue
        for h,v in b.items():
            c[tuple(i+j for i,j in zip(k,h))]+=u*v
    return c
@lru_cache(None)
def gram(exprs):
    # Two times each squared length, represented in the integer Laurent ring.
    lengths=[]
    for f in exprs:
        out=Counter()
        for k,c in f:
            out[k]+=c;out[tuple(-i for i in k)]+=c
        lengths.append(out)
    edges=dict(zip(combinations(range(4),2),lengths))
    matrix=[]
    for i in range(1,4):
        row=[]
        for j in range(1,4):
            e=plus(edges[0,i],edges[0,j])
            if i!=j:e=plus(e,edges[tuple(sorted((i,j)))],-1)
            row.append(e)
        matrix.append(row)
    out=Counter()
    for p in permutations(range(3)):
        s=(-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
        v=times(times(matrix[0][p[0]],matrix[1][p[1]]),matrix[2][p[2]])
        out=plus(out,v,s)
    reduced=Counter()
    for k,c in out.items():
        if not c:continue
        assert c%8==0
        reduced[k if positive(k) else tuple(-j for j in k)]+=c//8
    return tuple(sorted((k,c) for k,c in reduced.items() if c))

def main():
    from pathlib import Path
    from thirteen_multi_geometry import angular_coordinates
    data=Path(__file__).resolve().parents[1]/'global_forcing'/'two_three_eight_ranks.txt'
    count=entries=0
    for line in data.read_text().splitlines():
        tag,payload,label,data=line.split()
        if tag=='shape':
            J=tuple(map(int,payload[:-1].split(',')));K=tuple(i for i in range(13) if int(data)>>i&1)
        else:
            b=tuple(map(int,payload));raw=raw_chords(J,K,b)
            assert raw==angular_coordinates(J,K,b)
            count+=1;entries+=len(raw)
    print('word geometries',count,'within-component squared chord polynomials',entries)
if __name__=='__main__':main()
