from itertools import combinations
from functools import lru_cache
@lru_cache(None)
def partitions(n):
    if n==0:return ((),)
    out=[]
    for p in partitions(n-1):
        out.append(p+( (n-1,), ))
        for j in range(len(p)):
            out.append(p[:j]+(p[j]+(n-1,),)+p[j+1:])
    return tuple(out)
def components(n,E):
    left=set(range(n));res=[]
    while left:
        v=left.pop(); seen={v};todo=[v]
        while todo:
            x=todo.pop()
            for a,b in E:
                y=b if a==x else a if b==x else -1
                if y in left:left.remove(y);seen.add(y);todo.append(y)
        res.append(tuple(sorted(seen)))
    return res
def crosses(E,P):
    q={v:i for i,b in enumerate(P) for v in b}
    return [(q[a],q[b]) for a,b in E if q[a]!=q[b]]
def strength(n,E,k,s):
    return all(len(crosses(E,P))>k*(len(P)-1)+s for P in partitions(n) if len(P)>1)
def robust(n,E,k,s):
    for a in range(min(s,len(E))+1):
        for D in combinations(E,a):
            F=set(E)-set(D)
            for C in components(n,F):
                idx={v:i for i,v in enumerate(C)}
                if not strength(len(C),[(idx[u],idx[v]) for u,v in F if u in idx and v in idx],k,0):return False
    return True
stats=dict(connected_graphs=0,threshold_pairs=0,weak_partitions=0,contractions=0,subset_checks=0)
for n in range(2,6):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        E=[e for j,e in enumerate(pairs) if (mask>>j)&1]
        if len(components(n,E))!=1:continue
        stats['connected_graphs']+=1
        for k in (1,2):
            for s in (0,1,2):
                stats['threshold_pairs']+=1
                assert strength(n,E,k,s)==robust(n,E,k,s),(n,E,k,s)
                for P in partitions(n):
                    t=len(P)
                    if t<2 or len(crosses(E,P))>k*(t-1)+s:continue
                    stats['weak_partitions']+=1
                    while True:
                        t=len(P); Q=crosses(E,P); bad=None
                        for a in range(2,t+1):
                            for U in combinations(range(t),a):
                                stats['subset_checks']+=1
                                if sum(x in U and y in U for x,y in Q)>k*(a-1)+s:
                                    bad=U;break
                            if bad:break
                        if bad is None:break
                        assert len(bad)<t
                        P=tuple(b for i,b in enumerate(P) if i not in bad)+(tuple(v for i in bad for v in P[i]),)
                        assert 2<=len(P)<t and len(crosses(E,P))<=k*(len(P)-1)+s
                        stats['contractions']+=1
                    assert crosses(E,P)
print(stats)
