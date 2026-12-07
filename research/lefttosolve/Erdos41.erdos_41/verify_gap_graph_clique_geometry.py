"""Exact integer tests for local difference-graph geometry (not a Lean checker)."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random
def is_b3(a):
    sums=[sum(x) for x in combinations_with_replacement(a,3)]
    return len(sums)==len(set(sums))
rng = Random(41061207)

def row(n):
    a=[0]
    while len(a)<n:
        x=a[-1]+rng.randrange(1,17)
        while not is_b3(a+[x]): x+=1
        a.append(x)
    return a

def check(A, counts):
    assert is_b3(A)
    D={a-b:(a,b) for a,b in product(A, repeat=2) if a!=b}
    assert len(D)==len(A)*(len(A)-1)
    ds=set(D)
    def edges(W):
        return [(u,v) for u,v in combinations(sorted(W),2) if u-v in ds]
    # Independent generation of all pair-multiset representations.
    pairs=list(combinations_with_replacement(A,2))
    reps=defaultdict(list)
    for P,N in product(pairs,repeat=2):
        t=sum(P)-sum(N)
        if t and t not in ds:
            assert not set(P)&set(N)
            reps[t].append((P,N))
    support_size={sum(M):len(set(M)) for M in pairs}
    assert len(support_size)==len(pairs)
    # Compare actual common neighborhoods to the predicted rectangle / clique components.
    Wmap=defaultdict(set)
    for u,v in product(ds,repeat=2):
        if u+v: Wmap[u+v].add(u)
    full_anchor_defect=0
    for t in set(Wmap)|set(reps)|ds:
        W=Wmap[t]
        if t in ds:
            a,b=D[t]
            groups=[{a-c for c in A if c not in (a,b)}, {c-b for c in A if c not in (a,b)}]
            assert not groups[0]&groups[1]
            assert W==groups[0]|groups[1]
            predicted={tuple(sorted(e)) for G in groups for e in combinations(G,2)}
            assert set(edges(W))==predicted
            counts['edge_neighborhoods']+=1
        else:
            used_plus=set();used_minus=set();expected=set();predicted=set()
            for P,N in reps[t]:
                p,q=set(P),set(N)
                assert not p&used_plus and not q&used_minus
                used_plus|=p;used_minus|=q
                labels={a-b:(a,b) for a,b in product(p,q)}
                assert len(labels)==len(p)*len(q) and not expected&set(labels)
                expected|=set(labels)
                predicted|={tuple(sorted((u,v))) for u,v in combinations(labels,2) if labels[u][0]==labels[v][0] or labels[u][1]==labels[v][1]}
                counts[f'rectangle_{len(p)}x{len(q)}']+=1
            assert W==expected
            actual=set(edges(W));assert actual==predicted
            assert len(actual)<=len(W)
            counts['nonedge_neighborhoods']+=1
            full_anchor_defect+=len(actual)
            if W:
                # All anchors and selected sub-neighborhoods, exact energy via direct sum counts.
                for _ in range(3):
                    P={x for x in A if rng.randrange(3)!=0}
                    U={w for w in W if rng.randrange(3)!=0}
                    dP={a-b for a,b in product(P,repeat=2) if a!=b}
                    e=sum(u-v in dP for u,v in combinations(U,2))
                    full_e=sum(u-v in dP for u,v in combinations(W,2))
                    assert full_e==sum(support_size.get(a+b-t,0)+support_size.get(a+b+t,0) for a,b in combinations(P,2))
                    counts['exact_defect_profile']+=1
                    assert e<=min(len(U),2*len(P))
                    r=Counter(p+w for p,w in product(P,U))
                    assert sum(v*v for v in r.values())==len(P)*len(U)+2*e
                    assert max(r.values(),default=0)<=2
                    assert len(r)==len(P)*len(U)-e
                    assert sum(v==2 for v in r.values())==e
                    counts['anchor_energy_checks']+=1
    assert full_anchor_defect==len(A)*(len(A)-1)*(len(A)-2)**2
    counts['integrated_defect']+=1
    # Pairwise different-color cliques, including overlap and arbitrary truncations.
    for _ in range(120):
        B=A[:];rng.shuffle(B);cut=rng.randrange(1,len(B));P=set(B[:cut]);rest=B[cut:]
        qcut=rng.randrange(1,len(rest)+1);Q=set(rest[:qcut]);R=set(rest[qcut:])
        sp=rng.choice((-1,1));sq=rng.choice((-1,1))
        z=rng.choice(list(ds));v=z+sp*rng.choice(list(P))-sq*rng.choice(list(Q))
        v+=rng.choice((0,0,0,rng.choice(list(ds)),rng.randrange(-10,11)))
        C={z+sp*p for p in P};F={v+sq*q for q in Q}
        assert len(C&F)<=1
        # Maximal full monochromatic cliques may be truncated to any ambient test set.
        T={x for x in C|F if rng.randrange(5)!=0};C&=T;F&=T
        shared=C&F;C-=shared;F-=shared
        internal={a-b for block in (P,Q,R) for a,b in product(block,repeat=2) if a!=b}
        E=[(c,f) for c,f in product(C,F) if c-f in internal]
        left=Counter(c for c,f in E);right=Counter(f for c,f in E)
        assert all(d<=2 for d in left.values()) and all(d<=2 for d in right.values())
        assert all(left[c]==1 or right[f]==1 for c,f in E)
        if shared: assert not E
        assert 3*len(E)<=2*(len(C)+len(F))
        # Integer weighted Cauchy-Schwarz spectral bound squared, no floating point.
        u={c:rng.randrange(-8,9) for c in C};w={f:rng.randrange(-8,9) for f in F}
        assert sum(u[c]*w[f] for c,f in E)**2<=2*sum(x*x for x in u.values())*sum(x*x for x in w.values())
        counts['cross_clique_checks']+=1
        counts['cross_clique_edges']+=len(E)
        counts['two_edge_stars']+=sum(d==2 for d in left.values())+sum(d==2 for d in right.values())
    # Clique-constrained common-neighbor disjointness across colors.
    for _ in range(30):
        B=A[:];rng.shuffle(B);cut=rng.randrange(1,len(B));P=set(B[:cut]);Q=set(B[cut:])
        DP={a-b for a,b in product(P,repeat=2) if a!=b}
        DQ={a-b for a,b in product(Q,repeat=2) if a!=b}
        if not DQ:continue
        t0=rng.choice(list(DQ))+rng.choice(list(DQ))
        z=t0-rng.choice(list(P));sgn=rng.choice((-1,1));C={z+sgn*p for p in P}
        Wsets=[{w for w in DQ if t-w in DQ} for t in C]
        assert sum(map(len,Wsets))==len(set().union(*Wsets))
        counts['cross_color_neighborhood_checks']+=1
    counts['rows']+=1

if __name__=='__main__':
    counts=Counter()
    for A in ([0,1,4,13],[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074],*[row(rng.randrange(5,11)) for _ in range(48)]):
        check(A,counts)
    print(dict(sorted(counts.items())))
