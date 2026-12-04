"""Test odd-index factorization of the marked-matching permutation lattice.

All masks are images of a distinguished basis vector under explicit integral
correspondences, reduced modulo 2. A positive result can be lifted by taking
the adjugate of an odd-determinant equivariant integer endomorphism.
"""
from itertools import permutations, combinations
from functools import reduce
from operator import xor
from collections import defaultdict
import json
from pathlib import Path

perms=list(permutations(range(6)))
index={p:i for i,p in enumerate(perms)}
n=len(perms)
mul=[[index[tuple(p[i] for i in q)] for q in perms] for p in perms]
inv=[next(j for j in range(n) if row[j]==0) for row in mul]
def cosets(H):
    classes=[]
    idx={}
    for g in range(n):
        if g in idx: continue
        clas={mul[g][h] for h in H}
        for c in clas: idx[c]=len(classes)
        classes.append(g)
    action=[[idx[mul[g][q]] for q in classes] for g in range(n)]
    return classes,action
ds=[frozenset(s) for s in combinations(range(6),2)]
match=sorted(set(frozenset((a,b,c)) for a,b,c in combinations(ds,3) if len(a|b|c)==6),key=lambda v:sorted([tuple(sorted(a)) for a in v]))
fact=sorted(set(frozenset((a,b,c,d,e)) for a,b,c,d,e in combinations(match,5) if len(a|b|c|d|e)==15),key=str)
def im(p,s,depth):
    if depth==0:return p[s]
    return frozenset(im(p,z,depth-1) for z in s)
def stab(o,depth):return {g for g,p in enumerate(perms) if im(p,o,depth)==o}
mark={g for g,p in enumerate(perms) if {p[0],p[1]}=={0,1} and {frozenset((p[2],p[3])),frozenset((p[4],p[5]))}=={frozenset((2,3)),frozenset((4,5))}}
represent,action=cosets(mark)
assert len(represent)==45
def orbits(H,ac):
    seen=set()
    for i in range(len(ac[0])):
        if i in seen:continue
        orbit={ac[g][i] for g in H}
        seen|=orbit
        yield orbit
def bitset(S):return sum(1<<i for i in S)
def addrow(r,w,pivs):
    while r:
        i=r.bit_length()-1
        if i not in pivs:
            pivs[i]=(r,w)
            return
        u,v=pivs[i];r^=u;w^=v
def elim(r,pivs):
    result=0
    while r:
        i=r.bit_length()-1
        if i not in pivs:return None
        u,v=pivs[i];r^=u;result^=v
    return result
allg=set(range(n))
even={g for g,p in enumerate(perms) if sum(p[i]>p[j] for i,j in combinations(range(6),2))%2==0}
duads=[stab(d,1) for d in ds]
matchst=[stab(m,2) for m in match]
points=[stab(i,0) for i in range(6)]
outers=[stab(m,3) for m in fact]
threes=[stab(frozenset(s),1) for s in combinations(range(6),3)]
part3=[stab(frozenset((s,frozenset(range(6))-s)),2) for s in map(frozenset,combinations(range(6),3))]
alljs={}
def push(H,name):
    if len(H)<=16:return
    k=frozenset(H)
    if k not in alljs:alljs[k]=name
push(allg,'S6');push(even,'A6')
for group,name in ((points,'point'),(outers,'outer point'),(duads,'pair'),(matchst,'matching'),(threes,'3-set'),(part3,'3+3')):
    for i,H in enumerate(group):
        push(H,f'{name} {i}')
        push(H & even,f'{name} {i} even')
base=list(alljs.items())
for i,(H,hn) in enumerate(base):
    for J,jn in base[:i]:
        push(H&J,hn+' & '+jn)
    # Normalizers of 5-cycle groups (index 36) may be needed.
for g,p in enumerate(perms):
    subgroup={0};q=g
    while q not in subgroup:subgroup.add(q);q=mul[q][g]
    if len(subgroup)!=5:continue
    norm={h for h in range(n) if mul[mul[h][g]][inv[h]] in subgroup}
    push(norm,'5-normalizer')
def conjugate(H,g):return frozenset(mul[mul[g][h]][inv[g]] for h in H)
chosen=[];seen=set()
for H,name in sorted(alljs.items(),key=lambda a:-len(a[0])):
    if H in seen:continue
    chosen.append((H,name));seen|={conjugate(H,g) for g in range(n)}
proof=[];basis={};stats=[]
for J,name in chosen:
    rep,subact=cosets(J);before=len(basis)
    for i,U in enumerate(orbits(mark,subact)):
        for j,V in enumerate(orbits(J,action)):
            u=reduce(xor,(bitset(action[rep[d]][t] for t in V) for d in U),0)
            if not u:continue
            ind=len(proof)
            proof.append([name,len(rep),i,j,u])
            addrow(u,1<<ind,basis)
    stats.append((name,len(rep),len(basis)-before))
    out=elim(1,basis)
    if out is not None:break
result={'tested':stats,'marked_suborbits':len(list(orbits(mark,action))),'span_rank':len(basis),'success':out is not None,
        'witness':[p for i,p in enumerate(proof) if out is not None and out>>i&1]}
print(result)
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
