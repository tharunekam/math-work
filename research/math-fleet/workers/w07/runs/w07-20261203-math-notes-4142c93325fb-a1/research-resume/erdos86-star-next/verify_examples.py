"""Independent full-cube verification of every reported quotient maximum example.

Enumerates every star mask at every original cube vertex and evaluates the
defect directly on its changed squares. No degree identity or solver required.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent


def expand_periodic(cols, kept):
    n=len(cols)
    syndrome=[0]
    for b in cols:
        syndrome += [a ^ b for a in syndrome]
    q=max(syndrome)+1
    index={}
    for i,b in enumerate(cols):
        for a in range(q):
            if a <= (a ^ b):
                index[i,a]=len(index)
    return [[(kept>>index[i,min(a,a^b)])&1 for i,b in enumerate(cols)] for a in syndrome]


def expand_blocks(blocks, kept):
    n=sum(blocks)
    block=sum(([i]*k for i,k in enumerate(blocks)),[])
    def key(v,i):
        w=v&~(1<<i)
        return block[i],tuple(sum((w>>j)&1 for j in range(n) if block[j]==g) for g in range(len(blocks)))
    index={}
    for v in range(1<<n):
        for i in range(n):
            index.setdefault(key(v,i),len(index))
    return [[(kept>>index[key(v,i)])&1 for i in range(n)] for v in range(1<<n)]


def face(i0,i1,j0,j1):
    if i0+i1+j0+j1==4:return None
    if i0+i1+j0+j1==0:return 1
    return -int((i0==i1==1 and j0==j1==0) or (j0==j1==1 and i0==i1==0))


def check(edges, claimed):
    n=len(edges[0]); pairs=list(combinations(range(n),2)); actual=0
    for v,star in enumerate(edges):
        for i,j in pairs:
            if (v>>i)&1 or (v>>j)&1:continue
            delta=face(star[i],edges[v^(1<<j)][i],star[j],edges[v^(1<<i)][j])
            assert delta is not None
            actual+=delta
    assert actual==claimed,(actual,claimed)
    for v,star in enumerate(edges):
        size=sum(star)
        def score(mask):
            total=0
            for i,j in pairs:
                delta=face((mask>>i)&1,edges[v^(1<<j)][i],(mask>>j)&1,edges[v^(1<<i)][j])
                if delta is None:return None
                total+=delta
            return mask.bit_count(),-total
        old=score(sum(k<<i for i,k in enumerate(star)))
        for mask in range(1<<n):
            if mask.bit_count()<size:continue
            candidate=score(mask)
            assert candidate is None or candidate<=old
    return sum(map(sum,edges))//2,actual


if __name__=='__main__':
    files=['q6r3.log','q7r3.log','q6blocks.log','q7blocks.log']
    for name in files:
        census=Counter();checked=0
        for line in (HERE/name).read_text().splitlines():
            pieces=line.split()
            if len(pieces)<2:continue
            value=int(pieces[pieces.index('maxStarD')+1])
            if value==-99999:continue
            kept=int(pieces[-1],16)
            dims=list(map(int,pieces[1]))
            graph=(expand_periodic if pieces[0]=='cols' else expand_blocks)(dims,kept)
            census[check(graph,value)]+=1;checked+=1
        print(name, 'verified graphs',checked,'(edges,defect):multiplicity',sorted(census.items()),flush=True)
