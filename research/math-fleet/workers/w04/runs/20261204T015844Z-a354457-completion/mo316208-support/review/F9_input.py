import json
from pathlib import Path
from collections import defaultdict
from three_gadget import instance
from reconstruct_general import residues

folder=Path(__file__).resolve().parent;meta,_,_=instance(9);O=set(meta['free_out'])-{131};I=set(meta['free_in'])-{143};search=folder.parent/'search'
inc=json.loads((search/'C181-F9-opt.incumbent.json').read_text())['hh_edges'];groups=defaultdict(list)
for a,b in inc:groups[a+b].append((a,b))
base=list(map(tuple,groups.values()));assert all(not residues(t) for t in base)
tiles=[];seen=set();mapping=[]
for tile in base+json.loads((search/'wide104.tiles.json').read_text())+json.loads((folder/'C181-rare-tiles.json').read_text()):
    tile=tuple(sorted(map(tuple,tile)))
    if all(a in O and b in I for a,b in tile) and tile not in seen:
        seen.add(tile);tiles.append(tile)
for t in base:
    k=tuple(sorted(t))
    if k in seen:mapping.append(tiles.index(k))
(folder/'F9-inc-ids.txt').write_text(' '.join(map(str,mapping))+'\n')
(folder/'F9-rows.json').write_text(json.dumps(tiles,separators=(',',':'))+'\n')
with (folder/'F9-rows.txt').open('w') as f:
    print(len(O),*sorted(O),file=f);print(len(I),*sorted(I),file=f);print(len(tiles),file=f)
    for i,t in enumerate(tiles):print(i,len(t),*(x for e in t for x in e),file=f)
