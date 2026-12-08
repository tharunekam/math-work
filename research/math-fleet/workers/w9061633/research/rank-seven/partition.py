"""Exhaust rank seven by labelling a six-clique and partitioning its 15 pairs."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
import hashlib,json,sys
root=Path(__file__).resolve().parent
pairs=list(combinations(range(6),2))
pairbits={a:sum(1<<i for i,(x,y) in enumerate(pairs) if a>>x&1 and a>>y&1)
          for a in range(1,64) if a.bit_count()>=2}
through=[[m for m,z in pairbits.items() if z>>j&1] for j in range(15)]
classifications={}
examples=[list(map(int,line.split(','))) for line in
          (root/'rank-seven-masks.csv').read_text().splitlines()]
for index,rows in enumerate(examples):
    for others in combinations(range(7),6):
        if not all(rows[a]&rows[b] for a,b in combinations(others,2)):continue
        extra=next(i for i in range(7) if i not in others)
        for seq in permutations(others):
            ordered=[rows[k] for k in (*seq,extra)]
            cells=tuple(sorted(sum(1<<i for i,m in enumerate(ordered) if m>>p&1) for p in range(13)))
            existing=classifications.setdefault(cells,index)
            assert existing==index
witnesses = [line.split() for line in (root/'rank-seven-colorings.tsv').read_text().splitlines()]
assert len(witnesses) == len(examples)
palettes=Counter();verified_lines=0
for ms,(key,bound,digits) in zip(examples,witnesses,strict=True):
    assert ','.join(map(str,ms))==key
    pairs=[e for i in range(13) for j in range(i)
           if all(((e:=1<<i|1<<j)&m)!=e for m in ms)]
    full=sorted(ms+pairs);k=int(bound);assert len(full)==len(digits)
    used=[0]*k
    for line,c in zip(full,digits):
        col=int(c,16);assert col<k and not (used[col]&line)
        used[col]|=line
    palettes[k]+=1;verified_lines+=len(full)
stats=Counter();counts=Counter();reached=set()
def finish(sites):
    base=[sum(s>>i&1 for s in sites) for i in range(6)]
    missing=[range(max(0,3-n),6-n) for n in base]
    for private in product(*missing):
        z=13-len(sites)-sum(private)
        if not 0<=z<=5:continue
        sizes=[x+y for x,y in zip(base,private)]
        cost=sum(s*(s-1)//2-1 for s in sizes)
        if cost+2>23:continue
        stats['possible_private_multiplicities']+=1
        options=list(sites)+[1<<i for i,c in enumerate(private) if c]
        plain=list(sites)+[1<<i for i,c in enumerate(private) for j in range(c)]
        for r in range(max(0,3-z),min(len(options),5-z)+1):
            b=r+z
            if cost+b*(b-1)//2-1>23:continue
            for chosen in combinations(options,r):
                # A repeated first-line index gives two intersection points on the seventh line.
                union=0
                for m in chosen:
                    if m&union:break
                    union|=m
                else:
                    cells=plain.copy()
                    for m in chosen:cells[cells.index(m)]|=64
                    cells+= [64]*z
                    key=tuple(sorted(cells))
                    if key in reached:raise AssertionError('duplicate normalized labeling')
                    reached.add(key);counts[classifications[key]]+=1
def augment(left,sites):
    if not left:
        stats['complete_pair_partitions']+=1;finish(sites);return
    if len(sites)>=13:return
    j=(left&-left).bit_length()-1
    for m in through[j]:
        used=pairbits[m]
        if used&left==used:
            augment(left^used,sites+(m,))
augment((1<<15)-1,())
assert reached==set(classifications)
assert len(counts)==13
result={'labeled_normal_forms':len(reached),'unlabeled_models':len(counts),'forms_by_model':[counts[i] for i in range(13)],'search':dict(stats),'checked_coloring_limits':dict(palettes),'verified_lines':verified_lines,'normal_form_sha256':hashlib.sha256(''.join(','.join(map(str,t))+'\n' for t in sorted(reached)).encode()).hexdigest()}
print(json.dumps(result,indent=2))
