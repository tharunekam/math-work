from pathlib import Path
from itertools import combinations
from functools import reduce
from operator import xor
import json
b=Path(__file__).resolve().parent
g=json.loads((b/'geometric_halves.json').read_text())
pairs=list(combinations(range(6),2))
mat=sorted({tuple(sorted(z)) for z in combinations(pairs,3) if len(set(sum(z,())))==6})
pent=sorted(set(tuple(sorted(z)) for z in combinations(mat,5) if len(set(q for m in z for q in m))==15))
assert len(pent)==6 and len(mat)==15
mk=[]
for a in pairs:
    oth=sorted(set(range(6)).difference(a))
    for j in range(1,4):
        x=(oth[0],oth[j]);y=tuple(sorted(set(oth)-set(x)));mk.append((a,tuple(sorted((a,x,y)))))
def tr(rows,v):return sum(((v&r).bit_count()%2)<<i for i,r in enumerate(rows))
def ap(rows,v):return reduce(xor,(r for i,r in enumerate(rows) if v>>i&1),0)
P=[sum(1<<i for i,(a,m) in enumerate(mk) if a==p) for p in pairs]
L=[sum(1<<i for i,(a,m) in enumerate(mk) if m==s) for s in mat]
O=[sum(1<<i for i,m in enumerate(mat) if m in s) for s in pent]
def V(v):
    w=ap(L,v);return w^ap(P,tr(P,w))
def inv(v):return tr(L,V(tr(L,v)))
columns=g['columns'];zs=[sum(((c>>j)&1)<<i for i,c in enumerate(columns)) for j in range(192)]
ms=[inv(v) for v in zs];assert all(V(m)==z for m,z in zip(ms,zs))
def rank(ns):
    bs={}
    for t in ns:
        while t and (i:=t.bit_length()-1) in bs:t^=bs[i]
        if t:bs[t.bit_length()-1]=t
    return len(bs)
print('outerdegree-rank',rank([tr(O,v) for v in ms]),'image rank',rank(ms),'also Lnorm',rank([tr(O,tr(L,z)) for z in zs]))
