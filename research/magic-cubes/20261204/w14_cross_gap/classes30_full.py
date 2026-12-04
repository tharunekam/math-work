from itertools import product
from collections import Counter
from math import gcd
from functools import reduce
from pathlib import Path
import sys
import numpy as np
from inert_indices import normalize
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'w14_fixed_columns'))
from sieve import finite
q=5;R=6;M=30
V=sorted({normalize(v,q) for v in product(range(q),repeat=3) if any(v)})
coord={v:1<<i for i,v in enumerate(V)}
all_support={s:sum(coord[v] for v in V if all(not v[i] or s&(1<<i) for i in range(3))) for s in range(1,8)}
low=finite(q);stats=Counter();pair_units=Counter()
for a in product(range(M),repeat=3):
    if gcd(reduce(gcd,a),M)>1:continue
    mask=0
    for j in range(R):
        vals=[int(low[n*j%R]) for n in a]
        poles=[i for i,z in enumerate(vals) if z==-1]
        if poles:
            heavy=sum(1<<i for i in poles if a[i]%q==0)
            if heavy:
                mask|=all_support[heavy];continue
            vals=[pow(n,-1,q) if i in poles else 0 for i,n in enumerate(a)]
        elif not any(vals):
            vals=list(a)
        mask|=coord[normalize(vals,q)]
    stats[mask]+=1
    if all(n%q for n in a):pair_units[mask]+=1

def tally(c):
    masks=np.array(list(c),dtype=np.int64)
    counts=np.array([c[int(m)] for m in masks],dtype=np.int64)
    return sum(int(w)*int(counts[(masks&m)==0].sum()) for m,w in zip(masks,counts))
assert tally(pair_units)==55929216
print('all primitive residue triples mod30',sum(stats.values()),'distinct masks',len(stats),'ordered pairs',sum(stats.values())**2,'disjoint masks',tally(stats))
Path('classes30_full.tsv').write_text(''.join(f'{m} {c}\n' for m,c in sorted(stats.items())))
