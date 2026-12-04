from itertools import combinations
from collections import Counter

def core(families, P):
    history=[len(P)]
    paint={}
    while True:
        sides=[set().union(*(K for K in fam if K <= P)) for fam in families]
        Q=P & sides[0] & sides[1]
        if Q==P: break
        for p in P-Q:
            # red = 1, blue = 0. Opposite of any sole available color.
            paint[p]=0 if p in sides[1] else 1
        P=Q
        history.append(len(P))
    for p in P: paint[p]=1
    for c,fam in enumerate(families):
        for K in fam:
            if all(paint[p]==c for p in K):
                assert K<=P
    return P,history

def candidates(n,k,adj,E,L):
    E=tuple(E); W=tuple(range(n,n+len(E))); old=lambda x: x if x<n else E[x-n]
    P=set((e,w) for e in E for w in W)-L
    fam=[set(),set()]
    for K in combinations(range(n+len(E)),k):
        X=frozenset((e,w) for e in K if e in E for w in K if w in W)
        if not X or not X<=P: continue
        colors={adj(old(a),old(b)) for a,b in combinations(K,2) if (a,b) not in X}
        if len(colors)<=1:
            for c in ([0,1] if not colors else colors): fam[c].add(X)
    return fam,P

def run(n,k,adj,es):
    stats=Counter(); best=None
    for E in es:
        W=tuple(range(n,n+len(E)))
        for L in [set(),set(zip(E,W))]:
            fam,P=candidates(n,k,adj,E,L)
            Q,history=core(fam,P)
            stats[(bool(L),len(history)-1)]+=1
            drop=(history[1]-history[-1]) if len(history)>1 else 0
            if best is None or drop>best[0]: best=(drop,E,bool(L),history,tuple(map(len,fam)),sorted(Q))
    print(n,k,'stats',sorted(stats.items()),'best',best)

run(5,3,lambda a,b:int((a-b)%5 in (1,4)),(E for h in range(1,5) for E in combinations(range(5),h)))
q={i*i%17 for i in range(1,17)}
run(17,4,lambda a,b:int((a-b)%17 in q),[E for h in range(1,5) for E in list(combinations(range(17),h))[:40]]+[tuple(range(h)) for h in range(5,10)])
