import json
import sys
from pathlib import Path

folder=Path(__file__).parent;meta=json.loads((folder/'C181-field-cover.json').read_text())
source,sink=map(int,sys.argv[1:3]);O=set(meta['out'])-{sink};I=set(meta['in'])-{source}
allrows=json.loads((folder/'repair-rows.json').read_text())
tiles=[(i,t) for i,t in enumerate(allrows) if isinstance(t,list) and all(a in O and b in I for a,b in t)]
print(len(O),*sorted(O));print(len(I),*sorted(I));print(len(tiles));
for i,t in tiles:print(i,len(t),*(x for e in t for x in e))
