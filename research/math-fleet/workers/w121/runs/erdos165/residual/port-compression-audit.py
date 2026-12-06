import itertools,json
from functools import lru_cache

def subsets(n): return range(1<<n)
def independent(adj,mask):
    return all(not(adj[v]&mask) for v in range(len(adj)) if mask>>v&1)
def graphs(n):
    edges=list(itertools.combinations(range(n),2))
    for m in subsets(len(edges)):
        adj=[0]*n
        for k,(i,j) in enumerate(edges):
            if m>>k&1: adj[i]|=1<<j; adj[j]|=1<<i
        yield adj
def rank(adj): return max(m.bit_count() for m in subsets(len(adj)) if independent(adj,m))
def packing(adj):
    n=len(adj); triples=[]
    for I in itertools.combinations(range(n),3):
        if sum(bool(adj[u]>>v&1) for u,v in itertools.combinations(I,2))==1: triples.append(sum(1<<v for v in I))
    @lru_cache(None)
    def pack(rem): return max([0]+[1+pack(rem^t) for t in triples if t&rem==t])
    return pack((1<<n)-1)
def pair_min(adj):
    n=len(adj); isets=[m for m in subsets(n) if independent(adj,m) and m]
    options=[m for m in isets if m.bit_count()<=2]
    for k in range(n+1):
        for P in itertools.combinations_with_replacement(options,k):
            if all(sum(bool(m&v) for v in P)>=m.bit_count() for m in isets): return k
    raise AssertionError('singletons feasible')
# Check the exact pair-cover formula against all labelled simple graphs through 5 vertices.
count=0
for n in range(6):
    for adj in graphs(n):
        assert pair_min(adj)==n-packing(adj),(adj,pair_min(adj),packing(adj)); count+=1
# Exact port capacity for s<=2, p<=4. Enumerate private graphs and all
# multisets of up to p independent neighborhoods, including empty ones.
# Separately build the actual graph and compute independence rank by branching.
@lru_cache(None)
def actual_rank(adj,mask):
    if not mask:return 0
    v=(mask&-mask).bit_length()-1
    rest=mask^(1<<v)
    return max(actual_rank(adj,rest),1+actual_rank(adj,rest&~adj[v]))
cap={}; checks=0; rank_checks=0
for s in range(3):
  for p in range(s,5):
    best=0
    for n in range([0,2,5][s]+1):
      for adj in graphs(n):
        if rank(adj)>s or any((adj[u]&adj[v]) for u in range(n) for v in range(u+1,n) if adj[u]>>v&1):continue
        I=[m for m in subsets(n) if independent(adj,m)]
        for k in range(p+1):
          for P in itertools.combinations_with_replacement(I,k):
            formula=max(m.bit_count()+k-sum(bool(m&v) for v in P) for m in I)
            G=adj+[0]*k
            for j,v in enumerate(P,n):
              G[j]=v
              for i in range(n):
                if v>>i&1:G[i]|=1<<j
            exact=actual_rank(tuple(G),(1<<(n+k))-1)
            actual_rank.cache_clear()
            assert formula==exact
            rank_checks+=1
            if exact<=p:best=max(best,n+k)
            checks+=1
    expected= p if s==0 else (2 if p==1 else p+2) if s==1 else (5 if p==2 else 7 if p==3 else p+5)
    assert best==expected,(p,s,best,expected)
    cap[f'{p},{s}']=best
print(json.dumps({'all_graph_pair_cover_checks':count,'port_multisets':checks,'exact_rank_comparisons':rank_checks,'capacities':cap,'passed':True},indent=2))
