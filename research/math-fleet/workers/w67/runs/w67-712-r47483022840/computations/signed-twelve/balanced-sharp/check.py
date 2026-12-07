"""Independently count ordinary edges, legal outgoing links and nonfork holes."""
from itertools import combinations
from math import comb
import json
def verify(m):
    side=lambda x:x//m
    n=3*m
    def edge(t):
        a,b,c=map(side,t)
        if len({a,b,c})==3:return True
        if a==b==c:return False
        repeat=a if a in (b,c) else b
        return (repeat+1)%3 in (a,b,c)
    edges={e for e in combinations(range(n),3) if edge(e)}
    degrees=[];counts=[]; samples=0
    for i in range(n):
        links=[sum(1<<v for v in e if v!=i) for e in edges if i in e]
        avail=((1<<n)-1)^(1<<i)
        best=k=0;mask=avail
        while True:
            samples+=1
            if not any(mask&link==link for link in links):
                if mask.bit_count()>best:best=mask.bit_count();k=0
                if mask.bit_count()==best:k+=1
            if not mask:break
            mask=(mask-1)&avail
        degrees.append(best);counts.append(k)
    pairs={(i,j) for i in range(n) for j in range(n) if side(j)==(side(i)+1)%3}
    holes=[e for e in combinations(range(n),3) if e not in edges and not any(all((i,j) in pairs for j in e if j!=i) for i in e)]
    assert all(len(set(map(side,e)))==1 for e in holes)
    assert all(d==m for d in degrees)
    assert len(holes)==3*comb(m,3) and len(edges)==m**3+3*m*comb(m,2)
    assert len(edges)-len(holes)==2*m**3-m
    return dict(m=m,ordinary=len(edges),minimum_holes=len(holes),signed=len(edges)-len(holes),max_outdegree=max(degrees),maximizing_outrows_per_vertex=counts[0],independent_subsets_tested=samples)
if __name__=='__main__':print(json.dumps([verify(j) for j in range(1,6)],indent=2))
