from itertools import combinations, product
from collections import Counter

def host(n):
    return [(v,i) for i in range(n) for v in range(1<<n) if not (v>>i)&1]

def lift_all(n, previous):
    edges, sub = host(n), host(n-1)
    index = {edge:k for k,edge in enumerate(edges)}
    index0 = {edge:k for k,edge in enumerate(sub)}
    high = 1 << (n-1)
    result=set()
    for a,b in product(previous, repeat=2):
        for first in (0,1):
            crosses=[first]
            for v in range(1,high):
                bit=(v & -v).bit_length()-1
                u=v^(1<<bit)
                e=index0[u,bit]
                crosses.append(2-((a>>e)&1)-((b>>e)&1)-crosses[u])
            if any(t not in (0,1) for t in crosses):
                continue
            if any(((a>>k)&1)+((b>>k)&1)+crosses[u]+crosses[u^(1<<i)]!=2
                   for k,(u,i) in enumerate(sub)):
                continue
            graph=sum(1<<index[v,n-1] for v in range(high) if crosses[v])
            for g,offset in ((a,0),(b,high)):
                graph|=sum(1<<index[v+offset,i] for k,(v,i) in enumerate(sub) if (g>>k)&1)
            result.add(graph)
    return result

def involutions(remaining):
    if not remaining:
        yield []
        return
    i,*others=remaining
    yield from ([ (i,) ]+tail for tail in involutions(others))
    for j in others:
        yield from ([ (i,j) ]+tail for tail in involutions([k for k in others if k!=j]))

def predicted(n):
    ans={}
    for blocks in involutions(list(range(n))):
        for signs in product((-1,1),repeat=len(blocks)):
            data={}
            for block,sign in zip(blocks,signs):
                mask=((1<<n)-1)^sum(1<<i for i in block)
                for order,i in enumerate(block):
                    data[i]=(mask,sign*(-1)**order)
            edges=host(n)
            graph=sum(1<<k for k,(v,i) in enumerate(edges)
                      if data[i][1]*(-1)**((v&data[i][0]).bit_count())==1)
            assert graph not in ans
            ans[graph]=sum(len(b)==2 for b in blocks)
    return ans

def face_census(n, graph):
    edges=host(n)
    h={edge:(graph>>k)&1 for k,edge in enumerate(edges)}
    stats=Counter()
    for i,j in combinations(range(n),2):
        for v in range(1<<n):
            if (v>>i)&1 or (v>>j)&1:continue
            a,b,c,d=h[v,i],h[v^(1<<j),i],h[v,j],h[v^(1<<i),j]
            stats['unbalanced']+=a+b+c+d!=2
            stats['opposite']+=a==b and c==d and a!=c
    return stats

found={0,1}
for n in range(2,6):
    found=lift_all(n, found)
    target=predicted(n)
    assert found==set(target)
    for graph,k in target.items():
        s=face_census(n,graph)
        assert s['unbalanced']==0 and s['opposite']==k*2**(n-2)
    print(n,len(found),sorted(Counter(target.values()).items()))
