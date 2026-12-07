"""Exhaust small maximal triangle-free tripartite cores of minimum degree n."""
from collections import Counter
from itertools import permutations, product
import json

def check_size(n):
    total=0
    types=Counter()
    records=0
    P=list(permutations(range(n)))
    rows=list(product(range(1<<n),repeat=n))
    todo=set(rows)
    orbits={}
    while todo:
        a=min(todo)
        images=set()
        for p in P:
            ar=tuple(sum(1<<p[j] for j in range(n) if x>>j&1) for x in a)
            for q in P:
                images.add(tuple(ar[j] for j in q))
        assert images<=todo
        todo-=images
        orbits[a]=len(images)
    def forced(a,b):
        # All edges third->first that cannot complete any triangle.
        return tuple(sum(1<<i for i in range(n) if not any(
            a[i]>>j&1 and b[j]>>k&1 for j in range(n))) for k in range(n))
    for a,multiplicity in orbits.items():
        for b in rows:
            if any(sum(x>>j&1 for x in a)+b[j].bit_count()<n for j in range(n)):
                continue
            c=forced(a,b)
            if forced(b,c)!=a or forced(c,a)!=b:
                continue
            edges=(a,b,c)
            levels=[[r.bit_count() for r in M] for M in edges]
            if any(levels[i][j]+sum(r>>j&1 for r in edges[(i-1)%3])<n
                   for i in range(3) for j in range(n)):
                continue
            records+=1
            total+=multiplicity
            for i in range(3):
                for j,p in enumerate(levels[i]):
                    for k,q in enumerate(levels[(i+1)%3]):
                        e=bool(edges[i][j]>>k&1)
                        if p!=q:
                            assert (p>q)==e
                        elif e:
                            # Same-level outgoing edges partition the third phase.
                            assert all(bool(edges[(i+2)%3][h]>>j&1) != bool(
                                edges[(i+1)%3][k]>>h&1) for h in range(n))
            pattern=[]
            for z in sorted(set(sum(levels,[]))):
                parts=[[j for j,d in enumerate(keys) if d==z] for keys in levels]
                outdegrees=[[sum(edges[i][j]>>k&1 for k in parts[(i+1)%3])
                        for j in parts[i]] for i in range(3)]
                assert all(len(set(out))<=1 for out in outdegrees)
                if all(out and out[0]>0 for out in outdegrees):
                    assert all(2*out[0]==len(parts[(i+1)%3]) for i,out in enumerate(outdegrees))
                    twins=[]
                    for i,part in enumerate(parts):
                        buckets={}
                        for v in part:
                            key=(tuple(w for w in parts[(i+1)%3] if edges[i][v]>>w&1),
                                 tuple(w for w in parts[(i-1)%3] if edges[(i-1)%3][w]>>v&1))
                            buckets.setdefault(key,[]).append(v)
                        assert len(buckets)==2 and all(2*len(cell)==len(part) for cell in buckets.values())
                        twins.append(list(buckets.values()))
                    adj=[set() for _ in range(6)]
                    for i in range(3):
                        for j,S in enumerate(twins[i]):
                            for k,T in enumerate(twins[(i+1)%3]):
                                vals={edges[i][v]>>w&1 for v in S for w in T}
                                assert len(vals)==1
                                if vals=={1}:
                                    u,v=2*i+j,2*((i+1)%3)+k
                                    adj[u].add(v); adj[v].add(u)
                    assert all(len(s)==2 for s in adj)
                    reach={0}
                    for _ in range(6):
                        reach|=set.union(*(adj[k] for k in reach))
                    assert len(reach)==6
                    pattern.append('C')
                else:
                    pattern.append('P')
            types[''.join(pattern)]+=multiplicity
    return dict(phase_size=n,first_pair_orbits=len(orbits),labeled_cores=total,
                first_pair_reduced=records,ordered_level_models=dict(sorted(types.items())))
if __name__=='__main__':
    print(json.dumps([check_size(n) for n in (1,2,3)],indent=2))
