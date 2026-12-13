from itertools import product, combinations
from collections import Counter
# Independent tuple arithmetic, no bitmask and no candidate list derived from JS.
P=[p for p in product(range(3),repeat=3) if next((x for x in p if x),0)==1]
M=list(product(range(3),repeat=6)); fixed=M.index((1,0,0,0,1,0))
V=[[(sum(a*b for a,b in zip(m[:3],p))%3,sum(a*b for a,b in zip(m[3:],p))%3) for p in P] for m in M]
K={}
for i,j in combinations(range(len(M)),2):
    equal=[p for p in range(13) if V[i][p]==V[j][p]]
    if len(equal)==1: K[i,j]=K[j,i]=equal[0]
def status(A):
    bad=set()
    for i,j in combinations(A,2):
        p=K.get((i,j))
        if p is None:return None
        a,b=V[i][p]
        if any(V[k][p][0]==a or V[k][p][1]==b for k in A if k!=i and k!=j):
            bad.add(p)
            if len(bad)>1:return None
    return bad
# Directly generate each fixed-pair tuple using the hereditary status.
candidates=[i for i in range(729) if status((0,fixed,i)) is not None]
quads=[]; four=Counter(); five=Counter(); tested=0
for i,j in combinations(candidates,2):
    A=(0,fixed,i,j); b=status(A)
    if b is None:continue
    assert len(b)==1
    p=next(iter(b)); four[tuple(sorted(Counter(V[k][p] for k in A).values(),reverse=True))]+=1
    quads.append((A,p))
for A,p in quads:
    for k in candidates:
        if k<=A[-1]:continue
        tested+=1; B=(*A,k); b=status(B)
        if b is None:continue
        assert b=={p}
        five[tuple(sorted(Counter(V[j][p] for j in B).values(),reverse=True))]+=1
assert len(candidates)==279 and four=={(4,):195,(3,1):144,(2,2):216} and five=={(5,):485} and tested==51712
print('four',four,'five',five,'extensions',tested)
