from itertools import combinations
from collections import defaultdict,Counter
from interface_core_test import core, candidates

def matching(P):
    adj=defaultdict(list)
    for e,w in sorted(P): adj[e].append(w)
    m={}
    def dfs(e,seen):
        for w in adj[e]:
            if w in seen: continue
            seen.add(w)
            if w not in m or dfs(m[w],seen):
                m[w]=e
                return True
        return False
    return sum(dfs(e,set()) for e in adj)

def alternate(Q):
    neighbors=defaultdict(list)
    for e,w in Q:
        neighbors[e].append((e,w));neighbors[w].append((e,w))
    assert max(map(len,neighbors.values()),default=0)<=2
    unseen=set(Q); comps=[]
    while unseen:
        p=min(unseen);stack=[p];paint={p:0}
        while stack:
            v=stack.pop()
            for u in v:
                for q in neighbors[u]:
                    if q==v:continue
                    if q not in paint:
                        paint[q]=1-paint[v];stack.append(q)
                    else:assert paint[q]!=paint[v]
        unseen-=paint.keys();comps.append(paint)
    return comps

def check(n,k,adj,es):
    stats=Counter(); best=None; untrimmed=None
    for E in es:
        W=tuple(range(n,n+len(E)))
        for l in range(len(E)+1):
            L=set(zip(E[:l],W[:l]))
            fam,P=candidates(n,k,adj,E,L)
            Q,hist=core(fam,P)
            deg=Counter(v for p in Q for v in p)
            Z={v for v,d in deg.items() if d>2}
            Q0={p for p in Q if not Z.intersection(p)}
            comps=alternate(Q0)
            b=0;danger=set();paint={}
            for comp in comps:
                H=[{p for p,c in comp.items() if frozenset([p]) in fam[c^i]} for i in (0,1)]
                opt=min((matching(h),len(h),i) for i,h in enumerate(H))
                b+=opt[0];danger|=H[opt[2]]
                paint.update({p:c^opt[2] for p,c in comp.items()})
            for c,F in enumerate(fam):
                for K in F:
                    if K<=Q0 and all(paint[p]==c for p in K):
                        assert len(K)==1 and K<=danger
            assert len(W)-matching(L)<=len(Z)+b
            gain=matching(Q0)-b
            stats[(bool(Z),gain>0)]+=1
            if best is None or gain>best[0]:
                best=(gain,E,l,hist,len(Z),matching(Q0),b,sorted(Q0),sorted(danger))
            if not Z and gain>0 and (untrimmed is None or gain>untrimmed[0]):
                untrimmed=(gain,E,l,hist,matching(Q0),b,sorted(Q0),sorted(danger))
    print(n,k,'stats',sorted(stats.items()),'best',best,'untrimmed',untrimmed)

check(5,3,lambda a,b:int((a-b)%5 in (1,4)),[E for h in range(1,5) for E in combinations(range(5),h)])
q={i*i%17 for i in range(1,17)}
check(17,4,lambda a,b:int((a-b)%17 in q),[E for h in range(1,5) for E in list(combinations(range(17),h))[:10]]+[tuple(range(h)) for h in range(5,9)])
