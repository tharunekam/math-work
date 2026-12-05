"""Construct the actual adjacency lists and exhaustively check each graph tested."""
from collections import Counter
import hashlib
import json
from pathlib import Path

def example(p,t,k,r):
    n=t*p+r
    adj=[set() for _ in range(n)]
    def add(x,y):
        assert x!=y and y not in adj[x] and x not in adj[y]
        adj[x].add(y);adj[y].add(x)
    def remove(x,y):
        adj[x].remove(y);adj[y].remove(x)
    for i in range(t):
        for j in range(i+1,t):
            if min(j-i,t+i-j)>k//2:continue
            for x in range(p): add(i*p+x,j*p+(i*j-x)%p)
    for i in range(r):
        j=(i+1)%t
        center=(j*j*((p+1)//2))%p
        for offset in range(1,k//2+1):
            x,y=(center-offset)%p,(center+offset)%p
            for fiber in [x,y]:
                old=i*p+(i*j-fiber)%p
                remove(old,j*p+fiber)
                add(old,t*p+i)
            add(j*p+x,j*p+y)
    assert all(len(row)==k for row in adj)
    seen=set()
    for row in adj:
        s=sorted(row)
        for j,w in enumerate(s):
            for v in s[:j]:
                pair=(v,w)
                assert pair not in seen,(p,t,k,r,pair)
                seen.add(pair)
    assert len(seen)==n*k*(k-1)//2
    return adj

if __name__=="__main__":
    sizes=Counter()
    digest=hashlib.sha256()
    largest=None
    for p in [3,5,7,11,13,17,19]:
        for t in range(3,p+1):
            for k in range(2,t,2):
                for r in range(t+1):
                    g=example(p,t,k,r)
                    sizes[p]+=1
                    digest.update(json.dumps([p,t,k,r,[sorted(x) for x in g]],separators=(",",":")).encode())
                    largest=[p,t,k,r,len(g)]
    rec={"parameters":"All 3≤t≤p, even 2≤k<t and 0≤r≤t at every listed prime; n=t*p+r.","checks":["simple symmetric adjacency","all degrees equal k","each unordered vertex pair has at most one common neighbor"],"counts_by_prime":dict(sizes),"graphs":sum(sizes.values()),"adjacency_family_sha256":digest.hexdigest(),"last_example":largest}
    Path(__file__).with_name("apex-examples.json").write_text(json.dumps(rec,indent=2,ensure_ascii=False)+"\n")
    print(rec["graphs"],rec["last_example"],digest.hexdigest())
