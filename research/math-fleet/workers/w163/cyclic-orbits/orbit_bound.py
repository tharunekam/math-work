"""Strengthen the rainbow obstruction by exact optimization of single-orbit collisions."""
from collections import Counter, defaultdict
from pathlib import Path
import json
from math import comb
import numpy as np
from verify_cyclic import geometry

def lower_bound(n,k):
    _,classes,sets=geometry(n,k)
    index={t:i for orbit in classes.values() for i,t in enumerate(orbit)}
    weights=defaultdict(Counter)
    rainbow=0
    for triples in sets:
        domains=defaultdict(list)
        for b,i in triples: domains[b].append(i)
        repeated=[b for b,ts in domains.items() if len(ts)>1]
        if not repeated:
            rainbow+=1
        elif len(repeated)==1:
            b,=repeated;m=sum(1<<index[i] for i in domains[b])
            weights[b][m]+=1 << (comb(k,3)-len(domains))
    minima=[]
    for b,orbit in classes.items():
        # The last sign can be fixed to zero by complementing the whole block.
        masks=np.arange(1 << (len(orbit)-1),dtype=np.int32)
        cost=np.zeros_like(masks)
        for mask,w in weights[b].items():
            bits=masks & mask
            cost += np.where((bits==0)|(bits==mask),w,0).astype(np.int32)
        best=int(cost.argmin())
        minima.append({'block':b,'size':len(orbit),'minimum':int(cost[best]),'argmin_bits':best})
    return {'n':n,'k':k,'rainbow':rainbow,'lower_units':rainbow+sum(x['minimum'] for x in minima),
            'denominator':1 << (comb(k,3)-1),'single_block_minima':minima}
if __name__=='__main__':
    p=Path(__file__).resolve().parent
    rows=json.loads((p/'certificates.json').read_text())
    out=[lower_bound(r['n'],r['k']) for r in rows]
    assert all(x['lower_units']<=r['minimum_found_units'] for x,r in zip(out,rows))
    print(json.dumps(out,indent=2))
