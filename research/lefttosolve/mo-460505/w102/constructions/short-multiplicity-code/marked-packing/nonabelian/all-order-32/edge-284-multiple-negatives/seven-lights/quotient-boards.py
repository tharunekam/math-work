"""Quotient the fifteen labelled maximum-pair quadrangles by the full positive-core stabilizer."""
from collections import Counter,defaultdict
from itertools import permutations, product
import json
from pathlib import Path
import runpy
import numpy as np
R=runpy.run_path('orthogonal-negatives.py')
rr=R['rr'];coords=R['coords'];inverse=R['inverse']
powers=3**np.arange(7)
def canon(v):
    return np.minimum((v%3)@powers,((-v)%3)@powers)
def stabilizer(layout,x):
    blocks=layout['blocks']
    pairs=[tuple(b[:2]) for b in blocks]
    ends=[tuple(i for i,b in enumerate(blocks) if j in b[2:]) for j in range(6,13)]
    X=coords[x].T
    piv=rr(X)[0]
    T=inverse(X[:,piv])
    for p in permutations(range(6)):
        edge=[pairs.index(tuple(sorted((p[a],p[b])))) for a,b in pairs]
        images=[tuple(sorted(edge[e] for e in end)) for end in ends]
        if set(images)!=set(ends):
            continue
        perm=list(p)+[6+ends.index(end) for end in images]
        Y=X[:,perm]
        for s in product((1,2),repeat=6):
            linear=(Y[:,piv]*np.array((1,*s),dtype=np.int16))@T%3
            if np.array_equal(canon((linear@X).T),x[0:0]+[x[j] for j in perm]):
                yield np.array(edge,dtype=np.int16).argsort(),canon(coords@linear.T)
def main():
    layouts=json.loads(Path('layouts.json').read_text())
    groups={};neg_trans={};base_ids={};boards={};counts=Counter()
    source=Path('complete-double-cores.tsv')
    for i,line in enumerate(source.open()):
        row=list(map(int,line.split()))
        root,shape,word=row[:3]; x=row[3:16]; neg=tuple(sorted(row[16:23]))
        if root not in groups:groups[root]=list(stabilizer(layouts[shape],x))
        ns=(root,neg)
        if ns not in neg_trans:
            choices=defaultdict(list)
            for edge,g in groups[root]:choices[tuple(sorted(g[list(neg)]))].append((edge,g))
            best=min(choices);neg_trans[ns]=choices[best];base_ids[ns]=(root,tuple(map(int,best)))
        data=np.array(row[23:]).reshape(15,4)[:,2:]
        encoded=min(np.sort(g[data][edge],axis=1).astype('>u2').tobytes() for edge,g in neg_trans[ns])
        key=(base_ids[ns],encoded)
        if key not in boards:boards[key]=[i,0,shape]
        boards[key][1]+=1
    front=[dict(row=i,orbit_size=n,shape=s) for i,n,s in boards.values()]
    for f in front:counts[f['shape']]+=1
    print('signed bases with a board',len(set(base_ids.values())),'board orbits',len(front),'by shape',dict(counts),'stabilizers',{k:len(v) for k,v in groups.items()})
    Path('board-orbits.json').write_text(json.dumps(front,separators=(',',':'))+'\n')
if __name__=='__main__':main()
