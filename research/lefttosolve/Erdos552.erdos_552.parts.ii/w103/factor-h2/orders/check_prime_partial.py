"""Construct the graph and verify symmetry, simplicity, degree and uniqueness of two-step paths."""
import hashlib
import json
from itertools import combinations
from pathlib import Path


def graph(p, k, n):
    t, r = divmod(n, p)
    assert k % 2 == 0 and 2 <= k < t and n <= p*p
    labels = list(range(t))
    chosen = []
    pairs = []
    if r:
        inv = {i: pow(i, -1, p) for i in range(1,p)}
        pairs = [(i,inv[i]) for i in inv if i < inv[i]][:k//2]
        assert len(pairs) == k//2
        selected = [i for pair in pairs for i in pair]
        labels = selected + [i for i in range(1,p) if i not in selected][:t-k]
        chosen = [s for i in range(r//2) for s in (i,p-1-i)]
        if r % 2:
            chosen.append((p-1)//2)
        assert len(set(chosen)) == r
    position = {label:i for i,label in enumerate(labels)}
    assert len(position) == t
    adj = [set() for _ in range(n)]

    def join(v,w):
        assert v != w and w not in adj[v] and v not in adj[w]
        adj[v].add(w)
        adj[w].add(v)

    for i,a in enumerate(labels):
        for jump in range(1,k//2+1):
            j = (i+jump)%t
            b = labels[j]
            for x in range(p):
                join(i*p+x,j*p+(a*b-x)%p)
    for z,s in enumerate(chosen):
        for a in labels[:k]:
            join(t*p+z,position[a]*p+(-s)%p)
    for a,b in pairs:
        for s in chosen:
            v = position[a]*p+(-s)%p
            w = position[b]*p+(1+s)%p
            adj[v].remove(w)
            adj[w].remove(v)
    return adj


def audit(p,k,n):
    adj=graph(p,k,n)
    pairs=set()
    for v,neighbors in enumerate(adj):
        assert v not in neighbors and len(neighbors)==k
        assert all(v in adj[w] for w in neighbors)
        for x,y in combinations(sorted(neighbors),2):
            assert (x,y) not in pairs, (p,k,n,v,x,y)
            pairs.add((x,y))
    assert len(pairs)==n*k*(k-1)//2
    edges=''.join(f'{v} {w}\n' for v,A in enumerate(adj) for w in sorted(A) if v<w)
    return hashlib.sha256(edges.encode()).hexdigest()


if __name__=='__main__':
    records=[]
    for p in (3,5,7,11,13,17):
        for k in range(2,p,2):
            for n in range((k+1)*p,p*p+1):
                records.append((p,k,n,audit(p,k,n)))
    for p,k,t,r in ((19,16,17,18),(23,18,20,1),(29,26,28,27),(31,10,24,15)):
        n=t*p+r
        records.append((p,k,n,audit(p,k,n)))
    digest=hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest()
    output={'cases':len(records),'exhaustive_primes':[3,5,7,11,13,17],
            'exhaustive_domain':'all even k>=2 and (k+1)*p <= n <= p*p',
            'ordered_case_and_edge_digest_sha256':digest,'extra_cases':records[-4:]}
    print(json.dumps(output,indent=2))
