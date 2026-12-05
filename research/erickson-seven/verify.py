"""Reconstruct the homogeneous palettes and select an auditable cover for both shifts.
The homogeneous anchor construction is due to @ordinarybob (public Erickson desk).
"""
import hashlib
import json
from collections import defaultdict
from itertools import product
from pathlib import Path

here = Path(__file__).resolve().parent
gaps = [2,4,5,8,9,11,16,17,19,23,26,27,29,32,35,40,43,46,48,51,53,59,65,68,71,73,79,86,87,90,95,110,113,123,135,138,156,164,177,192,205]
shifts = {x+s for x in gaps for s in (1,2)}
want = {(c,m) for c in range(4,208) for m in shifts if m<c}
target_by_c = defaultdict(set)
seen = defaultdict(set)
def spectrum(dims,modes):
    a,b,d = dims
    def count(n,j):
        return (0, int(n>0), n)[modes[j]]
    def diag(x,i):return count(x*(x-1)//2,2*i)+count(x,2*i+1)
    return {1+diag(x,0)+diag(y,1)+diag(z,2)+count(x*y,6)+count(x*z,7)+count(y*z,8)
            for x,y,z in product(range(a+1),range(b+1),range(d+1))}
for name in ['models.txt','tail-models.txt']:
    for line in (here/name).read_text().splitlines():
        c,m,*model = map(int,line.split())
        assert (c,m) in want
        target_by_c[c].add(m)
        seen[c].add(tuple(model))
assert {(c,m) for c,targets in target_by_c.items() for m in targets} == want-{(139,13)}
compact=[]
for c in sorted(target_by_c):
    need=target_by_c[c].copy()
    possible=[]
    for params in sorted(seen[c]):
        dims, modes = params[:3],params[3:]
        assert len(modes)==9 and sum(dims)<=2*c
        spec=spectrum(dims,modes)
        assert max(spec)==c
        possible.append((params,need-spec))
    while need:
        params,covered=max(possible,key=lambda q:(len(q[1]&need),-sum(q[0][:3]),q[0]))
        witnessed=sorted(covered&need)
        assert witnessed
        compact.append(dict(c=c,sizes=params[:3],modes=params[3:],forbidden=witnessed))
        need.difference_update(witnessed)
(here/'finite-models.json').write_text(json.dumps(compact,separators=(',',':'))+'\n')
# Replay actual colored edges (three palettes are disjoint). For each selected
# class-size triple, use canonical prefixes. Within-class relabelings permute
# the color names, so the prefixes realize the complete spectrum.
tested=0
for case in compact:
    a,b,d=case['sizes'];f=case['modes'];n=a+b+d
    cls=[0]*a+[1]*b+[2]*d
    colors={};edge={}
    def palette_token(j,uv):
        if f[j]==0:return 0
        key=(j,None) if f[j]==1 else (j,uv)
        if key not in colors:colors[key]=len(colors)+1
        return colors[key]
    for i in range(n):
        edge[i,n]=1<<palette_token(2*cls[i]+1,i)
        for j in range(i):
            u,v=cls[j],cls[i]
            r=2*u if u==v else {(0,1):6,(0,2):7,(1,2):8}[(u,v)]
            edge[j,i]=1<<palette_token(r,(j,i))
    spec=set()
    def extend(mask,old,i):
        mask|=edge[i,n]
        for j in old:mask|=edge[min(i,j),max(i,j)]
        return mask
    aseen=[];am=1
    for x in range(a+1):
        bseen=aseen.copy();bm=am
        for y in range(b+1):
            dseen=bseen.copy();dm=bm
            for z in range(d+1):
                spec.add(dm.bit_count());tested+=1
                if z<d:
                    i=a+b+z;dm=extend(dm,dseen,i);dseen.append(i)
            if y<b:
                i=a+y;bm=extend(bm,bseen,i);bseen.append(i)
        if x<a:am=extend(am,aseen,x);aseen.append(x)
    assert spec==spectrum(case['sizes'],f) and max(spec)==case['c']
    assert spec.isdisjoint(case['forbidden'])
# Independent exceptional case: choose labels 0..5 in each F2^3 block, use a
# private color for each cross/plain edge, reserve a separate tail & attachment.
n=18
edges={}
for i in range(n):
    for j in range(i):
        r=i//6
        raw=('xor',r,(i%6)^(j%6)) if r<2 and r==j//6 else ('edge',j,i)
        edges[j,i]=raw
ids={s:h for h,s in enumerate(set(edges.values()))}
# Incrementally enumerate all subsets, using only O(n) bit masks.
spectrum_xor=set()
def visit(lo,active,palette):
    spectrum_xor.add(palette.bit_count())
    for j in range(lo,n):
        q=palette
        for i in active:q|=1<<ids[edges[i,j]]
        visit(j+1,active+[j],q)
visit(0,[],0)
assert len(ids)==137 and 11 not in spectrum_xor
gaps_rebuilt=set(range(206))
for n in range(32):
    for a in range(n//4+1):
        for b in range((n-4*a)//6+1):
            for d in range((n-4*a-6*b)//7+1):
                for e in range((n-4*a-6*b-7*d)//8+1):
                    gaps_rebuilt.discard(n*(n-1)//2-3*a-8*b-14*d-21*e)
assert gaps_rebuilt==set(gaps)
summary=dict(total_pairs=len(want),shifted_targets=sorted(shifts),homogeneous_pairs=sum(len(q['forbidden']) for q in compact),
             homogeneous_graphs=len(compact),class_size_patterns_replayed=tested,
             exception=dict(c=139,m=13,n=18,blocks=[6,6],singletons=6,subset_count=2**18,internal_spectrum=sorted(spectrum_xor)),
             sources={name:hashlib.sha256((here/name).read_bytes()).hexdigest() for name in ['search.cpp','target.cpp','models.txt','tail-models.txt','finite-models.json',Path(__file__).name]})
(here/'finite-audit.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({k:summary[k] for k in ['total_pairs','homogeneous_pairs','homogeneous_graphs','class_size_patterns_replayed']}))
