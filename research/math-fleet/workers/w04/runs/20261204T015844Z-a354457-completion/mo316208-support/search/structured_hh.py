"""Generate compact neutral HH tile families for high-gadget-count completion."""
from pathlib import Path
import json
from three_bridge import PACKET,pole_table
from paired_cap import geometry
C,base,bulk,O,I,rows=geometry();path=Path(__file__).parent
shapes=set();all_tiles=json.loads((path/'wide104.tiles.json').read_text())
for raw in all_tiles:
    es=tuple(sorted(map(tuple,raw)));mi=min(v for e in es for v in e);norm=tuple((a-mi,b-mi)for a,b in es)
    span=max(v for e in norm for v in e)
    if span<=36:shapes.add(norm)
for block in [PACKET[:4],PACKET[4:]]:
    mi=min(v for e in block for v in e)
    for t in (block,[(b,a)for a,b in block]):shapes.add(tuple(sorted((a-mi,b-mi)for a,b in t)))
tiles=set()
for shape in shapes:
    for center in range(150):
        es=tuple((a+center,b+center)for a,b in shape)
        if all(a in O and b in I and a>=0 and b>=0 and a!=131 and b!=143 for a,b in es):tiles.add(es)
(path/'C181-structured-tiles.json').write_text(json.dumps(sorted(tiles),separators=(',',':'))+'\n');print(len(shapes),len(tiles))
