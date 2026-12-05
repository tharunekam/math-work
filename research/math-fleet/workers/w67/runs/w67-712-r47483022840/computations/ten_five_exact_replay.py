from itertools import combinations
from collections import Counter
from functools import lru_cache

def masks(n,k):
    return [sum(1<<i for i in c) for c in combinations(range(n),k)]

def covered(family,q):
    return any(e&q==e for e in family)

def degrees(n,family):
    return [sum(e>>i&1 for e in family) for i in range(n)]

# One vertex is 0. Its three incident triples have one of the five link types.
links = ((6,24,96),(6,12,48),(6,12,10),(6,10,18),(6,12,24))
q8=masks(8,5)
all8=[]
for link in links:
    prefix=tuple(e|1 for e in link)
    wanted=[3-d for d in degrees(8,prefix)]
    pool=[e for e in masks(8,3) if not e&1]
    rows=[]
    for tail in combinations(pool,5):
        if degrees(8,tail)!=wanted: continue
        f=prefix+tail
        if all(covered(f,q) for q in q8): rows.append(f)
    all8+=rows
    print('8-link',link,'rows',len(rows),flush=True)

def extensions(n,parent,budget,degree_cap,first=False):
    caps=[q for q in masks(n,4) if not covered(parent,q)]
    pairs=masks(n,2)
    d=degrees(n,parent)
    pairs=[e for e in pairs if all(not(e>>i&1) or d[i]<degree_cap for i in range(n))]
    hits=[sum(1<<j for j,q in enumerate(caps) if e&q==e) for e in pairs]
    full=(1<<len(caps))-1
    # enumerate unordered pair choices, with the next uncovered cap as a branch.
    options=[[i for i,e in enumerate(pairs) if e&q==e] for q in caps]
    found=set(); seen=set()
    def dfs(chosen,rem,left):
        if chosen in seen:return False
        seen.add(chosen)
        if not rem:
            # All remaining edges can be filled in, if necessary. For these
            # stages exact-budget solutions are required, not just <= budget.
            if left==0:
                found.add(chosen);return first
            opts=range(len(pairs))
        else:
            if not left:return False
            mx=max((h&rem).bit_count() for h in hits)
            if mx*left<rem.bit_count():return False
            j=min((j for j in range(len(caps)) if rem>>j&1),key=lambda j:sum(not(chosen>>i&1) and all(not(pairs[i]>>v&1) or d[v]<degree_cap for v in range(n)) for i in options[j]))
            opts=options[j]
        if not left:return False
        for i in opts:
            if chosen>>i&1:continue
            e=pairs[i]; vs=[v for v in range(n) if e>>v&1]
            if any(d[v]>=degree_cap for v in vs):continue
            for v in vs:d[v]+=1
            result=dfs(chosen|(1<<i),rem&~hits[i],left-1)
            for v in vs:d[v]-=1
            if result:return True
        return False
    dfs(0,full,budget)
    return [parent+tuple(e|(1<<n) for i,e in enumerate(pairs) if x>>i&1) for x in sorted(found)],len(seen)

for b in (4,5):
    p9=[]; nodes9=nodes10=0
    for p in all8:
        rows,nodes=extensions(8,p,b,b);p9.extend(rows);nodes9+=nodes
    print('9-budget',b,'parents',len(p9),'states',nodes9,flush=True)
    for p in p9:
        rows,nodes=extensions(9,p,11-b,7,True);nodes10+=nodes
        assert not rows,rows
    print('10-budget',11-b,'states',nodes10,'no witnesses',flush=True)
print('PASS')
