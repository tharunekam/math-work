from itertools import combinations
from math import comb
from collections import Counter
N=3**7
V=[tuple((i//3**j)%3 for j in range(7)) for i in range(N)]
def encode(v):return sum(x*3**j for j,x in enumerate(v))
neg=[encode((-x%3 for x in a)) for a in V]
def normalize(i):return min(i,neg[i])
def add(i,j):return encode(((x+y)%3 for x,y in zip(V[i],V[j])))
def act(i,p):
    a=V[i]
    return encode((sum(comb(p,k)*a[j+k] for k in range(min(p,6-j)+1))%3 for j in range(7)))
P={normalize(i) for i in range(1,27)}
C=[]
for i in sorted(P):
    orb={normalize(act(i,p)) for p in range(9)}
    if len(orb)!=3:continue
    cap=orb|{1}
    if all(normalize(add(a,b)) not in cap and normalize(add(a,neg[b])) not in cap for a,b in combinations(cap,2)) and cap not in C:C.append(cap)
assert len(C)==3
# Each chart point has last digit 1. Label it by the minimum integer over its full cyclic orbit.
labels={i:min(act(i,p) for p in range(9)) for i in range(729,1458)}
reps=sorted(set(labels.values()))
assert len(reps)==81 and set(Counter(labels.values()).values())=={9}
ids={x:k for k,x in enumerate(reps)}
L={i:ids[j] for i,j in labels.items()}
# Enumerate affine lines by their minimum two points, not all unordered pairs.
lines=[]
for a,b in combinations(L,2):
    c=neg[add(a,b)]
    if b<c:lines.append(tuple(sorted({L[a],L[b],L[c]})))
assert len(lines)==729*728//6
for cap in C:
    edges=set(lines)
    # Each short direction at infinity produces a disallowed parallel class in the chart.
    for a in L:
        for d in cap:
            b=add(a,d); edges.add(tuple(sorted({L[a],L[b]})))
    singles={e[0] for e in edges if len(e)==1}
    pairs={e for e in edges if len(e)==2 and not singles.intersection(e)}
    triples={e for e in edges if len(e)==3 and not singles.intersection(e) and not any(p in pairs for p in combinations(e,2))}
    print('edges',len(singles),len(pairs),len(triples),flush=True)
    # Enumerate all possible increasing extensions, with no coloring or other upper bound beyond cardinality.
    pm=[0]*81; third={}
    for a,b in pairs:pm[a]|=1<<b;pm[b]|=1<<a
    for a,b,c in triples:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):third[i,j]=third.get((i,j),0)|(1<<k)
    visits=Counter();maxset=[]
    def dfs(chosen,mask):
        visits[len(chosen)]+=1
        if len(chosen)>len(maxset):maxset[:]=chosen
        if len(chosen)+mask.bit_count()<=len(maxset):return
        while mask:
            l=mask&-mask; i=l.bit_length()-1;mask^=l
            m=mask&~pm[i]
            for j in chosen:m&=~third.get((j,i),0)
            dfs(chosen+[i],m)
            if len(chosen)+mask.bit_count()<=len(maxset):return
    dfs([],sum(1<<i for i in range(81) if i not in singles))
    print('maximum',len(maxset),'witness',maxset,'visits',sum(visits.values()),'by depth',dict(sorted(visits.items())),flush=True)
    assert len(maxset)<12
    # Directly check the expanded extremal cap, independent of hyperedge pruning.
    witness=cap|{i for i in L if L[i] in maxset}
    assert len(witness)==4+9*len(maxset)
    assert all(normalize(add(a,b)) not in witness and normalize(add(a,neg[b])) not in witness for a,b in combinations(witness,2))
    print('expanded cap',len(witness),'direct pair checks',comb(len(witness),2),flush=True)
