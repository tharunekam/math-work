"""Complete known integral packing incidence counts with fewest initial overlaps in a beam."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import heapq,json,random
here=Path(__file__).parent;folder=here/'C181-float-pack';rows=json.loads((folder/'rows.json').read_text());r=json.loads((here/'C181-paired-walk.json').read_text());edge_id={frozenset(map(tuple,es)):i for i,(k,es) in enumerate(rows) if k is None};key_id={tuple(k):i for i,(k,es) in enumerate(rows) if k is not None};groups=defaultdict(list)
for a,b in r['hh_edges']:groups[a+b].append((a,b))
chosen=[key_id[r['center'],1,True]]+[key_id[tuple(k)]for k in r['optional_rows']]
def decompose(es):
    if not es:return []
    for n in [5,4,3]:
        for t in combinations(es,n):
            i=edge_id.get(frozenset(t));
            if i is None:continue
            remaining=[e for e in es if e not in t];d=decompose(remaining)
            if d is not None:return [i]+d
for es in groups.values():chosen+=decompose(es)
slots={s:i for i,s in enumerate(sorted({(a,0)for k,es in rows for a,b in es}|{(b,1)for k,es in rows for a,b in es}))};masks=[];classes=defaultdict(list)
for i,(k,es) in enumerate(rows):
    mask=sum((1<<slots[a,0])+(1<<slots[b,1])for a,b in es);masks.append(mask);c=len(es)if k is None else (6 if k[1:]==[1,True]else 7 if k[2] else 8);classes[c].append(i)
frozen=0
for i in chosen:assert not(frozen&masks[i]);frozen|=masks[i]
rng=random.Random(921);global_best=(100,[])
for prof in [[5,3,3],[4,4,3],[7,8,3,3],[8,7,3,3]]:
    beam=[(0,frozen,())]
    for c in prof:
        candidates=[]
        for cost,occupied,extra in beam:
            scores=((cost+(occupied&masks[i]).bit_count(),rng.random(),i)for i in classes[c]if i not in extra and i not in chosen)
            for z,noise,i in heapq.nsmallest(14,scores):candidates.append((z,noise,occupied|masks[i],extra+(i,)))
        candidates.sort();beam=[];seen=set()
        for z,_,m,es in candidates:
            if m in seen:continue
            seen.add(m);beam.append((z,m,es));
            if len(beam)>=70:break
    damage,_,ids=min(beam,key=lambda z:z[0]);print(prof,damage,flush=True)
    if damage<global_best[0]:global_best=(damage,chosen+list(ids));(folder/'collision-seed.txt').write_text(' '.join(map(str,global_best[1]))+'\n')
