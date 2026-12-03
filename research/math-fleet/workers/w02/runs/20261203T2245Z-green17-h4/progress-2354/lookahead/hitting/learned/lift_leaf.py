"""Prove red-only conflicts from sampled actual search leaves, using original clauses only."""
import json,hashlib
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
p=Path(__file__).resolve().parent
base_file=p.parent.parent.parent/'certificate/h4.cnf'
base_rows=base_file.read_text().splitlines()
base=[tuple(map(int,r.split()[:-1])) for r in base_rows[1:]]
idx={frozenset(c):i+1 for i,c in enumerate(base)}
pos=[(i,c) for i,c in enumerate(base,1) if min(c)>0]
learned={};hist=Counter();leafs=0
for line in (p/'leaves.txt').read_text().splitlines():
    edge,*rs=map(int,line.split());cid,positive=pos[edge];leafs+=1
    blocked={v:[] for v in positive}
    for v in (277,278):
        if v in blocked:blocked[v].append((0,idx[frozenset((-v,))]))
    def add(v,vs):
        if v not in blocked:return
        clause=frozenset([-v]+[-x for x in vs])
        if clause not in idx:return
        mask=sum(1<<j for j in vs)
        blocked[v].append((mask,idx[clause]))
    for a in rs:
        # Convert DIMACS positions to unit-spaced coordinates with endpoint 279.
        add(2*a-279,(a,))
        if (a+279)%2==0:add((a+279)//2,(a,))
    for a,b in combinations(rs,2):
        add(2*a-b,(a,b));add(2*b-a,(a,b))
        if (a+b)%2==0:add((a+b)//2,(a,b))
    groups=list(blocked.values())
    if not all(groups):continue
    full=sum(1<<v for v in rs);freq=Counter()
    for a in rs:
        freq[a]=sum(sum(bool(m&(1<<a)) for m,_ in g)/len(g) for g in groups)
    masks=[]
    for order in [sorted(rs,key=freq.get),rs[::-1]]:
        mask=full
        for a in order:
            reduced=mask & ~(1<<a)
            if all(any((m&reduced)==m for m,_ in g) for g in groups):mask=reduced
        masks.append(mask)
    mask=min(masks,key=int.bit_count)
    target=tuple(-a for a in sorted(rs) if mask&(1<<a))
    hist[len(target)]+=1
    if target in learned:continue
    hints=[next(h for m,h in g if m&mask==m) for g in groups]+[cid]
    vals={-v for v in target}
    for i,h in enumerate(hints):
        q=base[h-1];assert not (set(q)&vals)
        left=[v for v in q if -v not in vals]
        if i+1==len(hints):assert not left
        else:assert len(left)==1;vals.add(left[0])
    learned[target]=hints
counts=Counter(map(len,learned))
for width in [8,10,12,15,25]:
    pairs=[(q,learned[q]) for q in sorted(learned) if len(q)<=width]
    cnf=f'p cnf 278 {len(base)+len(pairs)}\n'+'\n'.join(base_rows[1:])+'\n'+''.join(' '.join(map(str,q))+' 0\n' for q,h in pairs)
    (p/f'width{width}.cnf').write_text(cnf)
    (p/f'width{width}.lrat').write_text(''.join(f'{21603+i} '+' '.join(map(str,q))+' 0 '+' '.join(map(str,h))+' 0\n' for i,(q,h) in enumerate(pairs)))
res={'sampled_leaves':leafs,'red_only':sum(hist.values()),'raw_widths':dict(sorted(hist.items())),'distinct_widths':dict(sorted(counts.items())),'verified_original_RUP':len(learned)}
(p/'learning.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res))
