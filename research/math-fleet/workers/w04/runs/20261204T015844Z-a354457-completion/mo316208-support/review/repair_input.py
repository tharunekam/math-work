"""Prepare the degree-cover repair instance, keeping both endpoints movable."""

import json
from pathlib import Path

folder=Path(__file__).resolve().parent
meta=json.loads((folder/'C181-field-cover.json').read_text())
O,I=meta['out'],meta['in']
offset=len(O)
slots={**{(a,0):i for i,a in enumerate(O)},**{(b,1):offset+i for i,b in enumerate(I)}}
markers=(len(slots),len(slots)+1)
groups=[];rows=[]
for path in (folder.parent/'search/wide104.tiles.json',folder/'C181-rare-tiles.json'):
    for tile in json.loads(path.read_text()):
        if not all((a,0) in slots and (b,1) in slots for a,b in tile):continue
        groups.append(tile)
        rows.append(sorted([slots[a,0] for a,b in tile]+[slots[b,1] for a,b in tile]))
for side,labels in enumerate((O,I)):
    for u in labels:
        groups.append({'side':side,'endpoint':u})
        rows.append([slots[u,side],markers[side]])
(folder/'repair-rows.json').write_text(json.dumps(groups,separators=(',',':'))+'\n')
with (folder/'repair-in.txt').open('w') as f:
    print(len(slots)+2,len(rows),file=f)
    for row in rows:print(len(row),*row,file=f)
