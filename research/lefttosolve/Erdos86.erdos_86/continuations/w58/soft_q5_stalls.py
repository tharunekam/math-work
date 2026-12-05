"""Exact replay of two Q5 soft-repair examples. No optimizer used."""
from itertools import combinations, product
import json

N=5
K=1<<(N-1)
EDGES=[(v,i) for i in range(N) for v in range(1<<N) if not v&(1<<i)]
E={e:1<<j for j,e in enumerate(EDGES)}
FACES={(v,i,j):sum(E[e] for e in ((v,i),(v,j),(v^(1<<i),j),(v^(1<<j),i))) for v in range(1<<N) for i,j in combinations(range(N),2) if not v&((1<<i)|(1<<j))}
LOWER_ENDPOINTS=((2,6,8,10,14,18,20,22,28,30),(0,1,4,5,8,13,16,20,25,28),(0,8,9,11,16,17,19,24,25,26,27),(1,2,4,5,6,16,18,19,21,22),(1,3,4,5,7,8,9,10,11,14))
H51=sum(E[v,i] for i,row in enumerate(LOWER_ENDPOINTS) for v in row)
H52=int('d6bc6e7a9bd7f59b9b79',16)

def empty_faces(g):return [key for key,f in FACES.items() if not g&f]
def squarefree(g):return all(g&f!=f for f in FACES.values())

def axis_replay(h,i,require_coverage):
    sites=[v for v in range(1<<N) if not v&(1<<i)]
    ix={v:j for j,v in enumerate(sites)}
    cross=[E[v,i] for v in sites]
    fixed=h&~sum(cross)
    L=[];Z=[]
    for v in sites:
        for j in range(N):
            if j==i or v&(1<<j):continue
            a,b=E[v,j],E[v^(1<<i),j]
            pair=(1<<ix[v])|(1<<ix[v^(1<<j)])
            if h&a and h&b:L.append((pair,a,b))
            elif not h&(a|b):Z.append(pair)
    best=-1;hard=-1;opts=[]
    for w in range(1<<K):
        if require_coverage and any(not w&z for z in Z):continue
        conf=[(a,b) for p,a,b in L if w&p==p]
        net=w.bit_count()-len(conf)
        if not conf:hard=max(hard,net)
        if net>best:best=net;opts=[]
        if net==best:opts.append((w,conf))
    best_empty=1000;best_g=None;best_d=None;choices=0;best_choices=0
    for w,conf in opts:
        base=fixed|sum(e for j,e in enumerate(cross) if w>>j&1)
        for dels in product(*conf):
            g=base&~sum(dels)
            assert squarefree(g) and g.bit_count()==fixed.bit_count()+best
            empties=empty_faces(g)
            if require_coverage:assert all(i not in f[1:] for f in empties)
            choices+=1
            if len(empties)<best_empty:
                best_empty=len(empties);best_g=g;best_d=len(dels);best_choices=0
            if len(empties)==best_empty:best_choices+=1
    return dict(axis=i,originalCrossings=(h&sum(cross)).bit_count(),hardNet=hard,softNet=best,softOptimumCrossingSets=len(opts),optimalDeletionChoices=choices,bestEmpty=best_empty,bestEmptyChoices=best_choices,bestGraph=hex(best_g),deletions=best_d,bestSize=best_g.bit_count())

assert squarefree(H51) and H51.bit_count()==51 and len(empty_faces(H51))==1
assert squarefree(H52) and H52.bit_count()==52 and len(empty_faces(H52))==1
repair=axis_replay(H51,2,True)
assert repair['bestSize']==51 and repair['bestEmpty']==0 and repair['deletions']==1
stall=[axis_replay(H52,i,False) for i in range(N)]
assert all(a['bestSize']==52 and a['bestEmpty']==1 for a in stall)
neutral=[]
prev=H52
for i,mask,empty in [(0,'d6bc6e7a9b97f59b5bf9',1),(3,'d6bc697e9b97f59b5bf9',0)]:
    g=int(mask,16)
    added=[e for j,e in enumerate(EDGES) if (g&~prev)>>j&1]
    deleted=[e for j,e in enumerate(EDGES) if (prev&~g)>>j&1]
    assert squarefree(g) and g.bit_count()==prev.bit_count()==52
    assert len(empty_faces(g))==empty and all(j==i for v,j in added)
    neutral.append(dict(axis=i,mask=hex(g),edges=g.bit_count(),empty=empty_faces(g),added=added,deleted=deleted))
    prev=g
print(json.dumps({'edgeEncoding':'direction first, increasing lower endpoint','old51':{'mask':hex(H51),'empty':empty_faces(H51),'softRepair':repair},'new52':{'mask':hex(H52),'empty':empty_faces(H52),'axes':stall,'neutralEscape':neutral}},indent=2))
