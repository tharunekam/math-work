from pathlib import Path
import json
from itertools import product

here=Path(__file__).resolve().parent
compact=json.loads((here/'models.json').read_text())
gaps={2,4,5,8,9,11,16,17,19,23,26,27,29,32,35,40,43,46,48,51,53,59,65,68,71,73,79,86,87,90,95,110,113,123,135,138,156,164,177,192,205}
expected={(c,m) for c in range(4,208) for m in ({x+1 for x in gaps}|{x+2 for x in gaps}) if m<c and all(m-s not in gaps or c-s in gaps for s in (1,2))}
actual=[(r['c'],m) for r in compact for m in r['forbidden']]
assert len(actual)==1349 and set(actual)==expected
def spectrum(dims,modes):
    a,b,d = dims
    def count(n,j):
        return (0, int(n>0), n)[modes[j]]
    def diag(x,i):return count(x*(x-1)//2,2*i)+count(x,2*i+1)
    return {1+diag(x,0)+diag(y,1)+diag(z,2)+count(x*y,6)+count(x*z,7)+count(y*z,8)
            for x,y,z in product(range(a+1),range(b+1),range(d+1))}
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
assert tested==15378
print(len(compact),len(actual),tested)
