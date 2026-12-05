from itertools import combinations
from collections import Counter
from functools import lru_cache

def masks(n,k): return [sum(1<<i for i in c) for c in combinations(range(n),k)]
def deg(n,F): return tuple(sum(e>>i&1 for e in F) for i in range(n))
def cover(F,q): return any(e&q==e for e in F)
# All 8-triple covers on eight points are cubic. Normalize the link of 0.
all8=[]
for link in ((6,24,96),(6,12,48),(6,12,10),(6,10,18),(6,12,24)):
    pre=tuple(e|1 for e in link)
    need=tuple(3-d for d in deg(8,pre));pool=masks(8,3);pool=[e for e in pool if not e&1]
    rows=[]
    for tail in combinations(pool,5):
        if deg(8,tail)!=need:continue
        F=pre+tail
        if all(cover(F,q) for q in masks(8,5)):rows.append(F)
    all8+=rows
    print('normalized cubic 8',link,len(rows),flush=True)

def extensions(F,n,b,cap,exact=None):
    caps=[q for q in masks(n,4) if not cover(F,q)]
    pairs=list(combinations(range(n),2));pm=[(1<<a)|(1<<b) for a,b in pairs]
    hits=[sum(1<<j for j,q in enumerate(caps) if p&q==p) for p in pm]
    opts=[[i for i,p in enumerate(pm) if p&q==p] for q in caps]
    seen=set();sol=[];d=list(deg(n,F))
    def visit(chosen,rem,left):
        if chosen in seen:return
        seen.add(chosen)
        if not left:
            if not rem and (exact is None or tuple(d)==exact):
                sol.append(F+tuple(p|1<<n for i,p in enumerate(pm) if chosen>>i&1))
            return
        if exact is not None and any(x>y or y-x>left for x,y in zip(d,exact)):return
        allowed={i for i,(a,b) in enumerate(pairs) if not chosen>>i&1 and d[a]<cap[a] and d[b]<cap[b]}
        if len(allowed)<left:return
        if rem:
            if max(((hits[i]&rem).bit_count() for i in allowed),default=0)*left<rem.bit_count():return
            rows=(set(opts[j])&allowed for j in range(len(caps)) if rem>>j&1)
            choices=min(rows,key=len)
        else:choices=allowed
        for i in sorted(choices):
            a,b=pairs[i];d[a]+=1;d[b]+=1
            visit(chosen|1<<i,rem&~hits[i],left-1)
            d[a]-=1;d[b]-=1
    visit(0,(1<<len(caps))-1,b)
    return sol,len(seen)

P9=[];nodes9=0
for F in all8:
    rows,nodes=extensions(F,8,6,(6,)*8);P9+=rows;nodes9+=nodes
print('14-triple parents',len(P9),'nodes',nodes9,flush=True)
P10=[];nodes10=0
for F in P9:
    # Vertex 8 cannot be used because its degree is already 6; exact final degrees all 6.
    rows,nodes=extensions(F,9,6,(6,)*9,(6,)*9);P10+=rows;nodes10+=nodes
print('regular 20 with zero pair',len(P10),'nodes',nodes10,flush=True)
for F in P10:
    assert len(F)==20 and deg(10,F)==(6,)*10 and all(cover(F,q) for q in masks(10,5))
    assert not any(e&768==768 for e in F)
print('distinct labelled rows',len({tuple(sorted(F)) for F in P10}),flush=True)
# Incidence-graph isomorphism (with distinct point/block colors) is exactly relabeling.
import networkx as nx
from networkx.algorithms import isomorphism

def incidence(F):
    G=nx.Graph();G.add_nodes_from(range(10),color=0)
    for j,e in enumerate(F,10):
        G.add_node(j,color=1);G.add_edges_from((i,j) for i in range(10) if e>>i&1)
    return G
reps=[];sizes=[]
for F in P10:
    G=incidence(F)
    for j,(R,H) in enumerate(reps):
        if nx.is_isomorphic(G,H,node_match=isomorphism.categorical_node_match('color',-1)):
            sizes[j]+=1;break
    else:reps.append((F,G));sizes.append(1)
print('isomorphism classes',len(reps),'sizes',sizes,flush=True)
for j,(F,G) in enumerate(reps):
    A,steps=extensions(F,10,9,(9,)*10)
    print('class',j,'parent',sorted(F),'first links',len(A),'nodes',steps,flush=True)
    terminal=0;states=0
    for P in A:
        caps=[q for q in masks(11,4) if not cover(P,q)]
        ordinary=masks(10,2);spokes=[1<<10|1<<v for v in range(10)]
        hits=[sum(1<<j for j,q in enumerate(caps) if p&q==p) for p in ordinary+spokes]
        opts=[[i for i,p in enumerate(ordinary) if p&q==p] for q in caps]
        @lru_cache(None)
        def dfs(b,rem):
            if not rem:return True
            if not b or max((h&rem).bit_count() for h in hits[:45])*b<rem.bit_count():return False
            j=min((j for j in range(len(caps)) if rem>>j&1),key=lambda j:len(opts[j]))
            return any(dfs(b-1,rem&~hits[i]) for i in opts[j])
        terminal+=sum(dfs(9,((1<<len(caps))-1)&~h) for h in hits[45:]);states+=dfs.cache_info().misses
    print('class',j,'one-spoke successes',terminal,'terminal states',states,flush=True)
# Unrestricted nine-pair obstruction, independent of the degree ceiling.
for j,(F,G) in enumerate(reps):
    caps=[q for q in masks(10,4) if not cover(F,q)]
    pairs=masks(10,2)
    hits=[sum(1<<j for j,q in enumerate(caps) if p&q==p) for p in pairs]
    opts=[[i for i,p in enumerate(pairs) if p&q==p] for q in caps]
    @lru_cache(None)
    def dfs(b,rem):
        if not rem:return True
        if not b or max((h&rem).bit_count() for h in hits)*b<rem.bit_count():return False
        j=min((j for j in range(len(caps)) if rem>>j&1),key=lambda j:len(opts[j]))
        return any(dfs(b-1,rem&~hits[i]) for i in opts[j])
    result=dfs(9,(1<<len(caps))-1)
    print('unrestricted',j,result,dfs.cache_info().misses,flush=True)
