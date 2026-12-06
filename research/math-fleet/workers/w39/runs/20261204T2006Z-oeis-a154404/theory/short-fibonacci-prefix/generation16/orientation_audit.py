# Finite regression of the balanced-allocation lemma, not the asymptotic theorem.
from itertools import combinations
from random import Random

def allocate(n, incidence):
    # Every prime label appears in one or two distinct strata.
    assigned=[[] for _ in range(n)]; adjacency=[[] for _ in range(n+1)]; edges=[]
    deg=[0]*n
    def add(a,b,label):
        j=len(edges);edges.append((a,b,label));adjacency[a].append(j);adjacency[b].append(j)
    for p,ss in enumerate(incidence):
        assert 1<=len(ss)<=2 and len(set(ss))==len(ss)
        for s in ss:deg[s]+=1
        if len(ss)==1:assigned[ss[0]].append(p)
        else:add(*ss,p)
    for s in range(n):
        if len(adjacency[s])%2:add(s,n,None)
    assert all(len(a)%2==0 for a in adjacency)
    used=[False]*len(edges)
    for start in range(n+1):
        stack=[start]
        while stack:
            v=stack[-1]
            while adjacency[v] and used[adjacency[v][-1]]:adjacency[v].pop()
            if not adjacency[v]:stack.pop();continue
            j=adjacency[v].pop();used[j]=True;a,b,p=edges[j];w=b if a==v else a
            if p is not None:assigned[w].append(p)
            stack.append(w)
    assert all(used)
    assert sorted(p for row in assigned for p in row)==list(range(len(incidence)))
    for s,row in enumerate(assigned):
        assert len(row)>=deg[s]//2 and all(s in incidence[p] for p in row)
    return sum(map(len,assigned))

checks=labels=0
for n in range(1,7):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        inc=[ss for j,ss in enumerate(pairs) if mask>>j&1]
        labels+=allocate(n,inc);checks+=1
rng=Random(154404)
for _ in range(4096):
    n=rng.randrange(1,25);inc=[]
    for _ in range(rng.randrange(0,200)):
        inc.append(tuple(rng.sample(range(n),rng.randrange(1,min(n,2)+1))))
    labels+=allocate(n,inc);checks+=1
print(f'{checks} incidence systems; {labels} prime labels allocated; all disjoint and every stratum gets at least floor(degree/2)')
