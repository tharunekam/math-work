"""Compact ordinary-arc pool for warm-starting the flexible bridge model."""
from pathlib import Path
import json
from paired_cap import geometry
from three_bridge import PACKET

base=Path(__file__).parent;C,f,b,O,I,rows=geometry();pool=set()
for name in ['C181-movable.incumbent.json','C181-F9-opt.incumbent.json','C181-prime-opt.incumbent.json','C181-target-lns/best.json']:
    for x,y in json.loads((base/name).read_text())['hh_edges']:
        pool.add((x,y))
for center in range(180):
    for a,b in PACKET:
        pool.add((center-a,center-b));pool.add((center-b,center-a))
    for k in [1,2]:
        for h in [3*k,6*k,-2*k]:
            pool.add((center-h,center+h));pool.add((center+h,center-h))
pool=sorted((a,b)for a,b in pool if a in O and b in I and a>=0 and b>=0 and a!=131 and b!=143)
(base/'C181-paired-pool.json').write_text(json.dumps(pool,separators=(',',':'))+'\n');print('ordinary arcs',len(pool))
