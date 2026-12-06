"""Bipartite two-copy matchings for the nonzero partner sheets."""
from itertools import product


def deficit(labels,n,step=1,axis_mask=None):
    if axis_mask is None:
        axis_mask=set(range(n))
    else:
        axis_mask={u%n for u in axis_mask}
    labels={z%n for z in labels}
    cells=list(product(sorted(labels),repeat=2))
    adj=[]
    for x,y in cells:
        cand={(u%n,v%n) for u,v in ((x,y),(x+step,y),(x-step,y),(x,y+step),(x,y-step))}
        adj.append([q for q in sorted(cand) if not(q[0]==0 and q[1] in axis_mask or q[1]==0 and q[0] in axis_mask)])
    owner={}
    def augment(copy,seen):
        for v in adj[copy//2]:
            if v in seen:continue
            seen.add(v)
            if v not in owner or augment(owner[v],seen):
                owner[v]=copy
                return True
        return False
    matched=sum(augment(copy,set()) for copy in range(2*len(cells)))
    assert matched==len(owner)==len(set(owner.values()))
    assert all(v in adj[copy//2] for v,copy in owner.items())
    return 2*len(cells)-matched


def main():
    # All cyclic gap patterns of {0,±t} or {0,±1,±t}, n odd >=19.
    rows=[]
    for five in (False,True):
        for gap,h in product((1,2,10),(1,21)):
            t=gap+int(five)
            n=2*t+h
            if n<19:continue
            W={0,t,-t} | ({1,-1} if five else set())
            full=deficit(W,n,axis_mask=set()); trimmed=deficit(W,n)
            if five and t==2:
                assert (full,trimmed)==(5,18)
            else:
                assert full==0 and trimmed<=6
            rows.append((five,gap,h,full,trimmed))
    assert deficit({0},21)==2
    # x=d/a=±2, {0,±1} in original units of a, step ±2.
    assert deficit({0,1,-1},21,2)==2
    # All sign-symmetric partial-axis deletions in the unique five-label residual.
    W={0,1,-1,2,-2}
    for bits in range(16):
        A={y for i in range(4) if bits>>i&1 for y in (i,-i)}
        k=len(A); eps=int(0 in A)
        loss=deficit(W,23,axis_mask=A)
        assert loss==5+2*k-eps
        assert loss+2<=2*(k+4-eps)
    print('All 3/5-label gap patterns and 16 partial-axis masks passed.',rows)


if __name__=='__main__':
    main()
