"""Follow all retained models by the W10 generalized-Pell projection, rich models first."""
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent/'prerequisites'))
from follow import search

folder=Path(__file__).resolve().parent/'coeff-24000-anchors-12'
rows=[list(map(int,x.split())) for x in (folder/'input-marks.tsv').read_text().splitlines()]
rows.sort(key=lambda a:(-len(a),a[:3]))
out=folder/'pell-100.jsonl'
seen=set()
if out.exists():
    for line in out.read_text().splitlines():
        seen.add(tuple(json.loads(line)['abc']))
with out.open('a',buffering=1) as fp:
    for row in rows:
        a=tuple(row[:3])
        if a in seen: continue
        r=search(a,10**100,8000)
        if r['status']=='completed':
            marks=dict(r['marks'])
            assert set(row[3:])=={n for n in marks if n<=10**6}
            if len(marks)>=6:print('SIX',a,list(marks),flush=True)
            r['marks']=[n for n in marks]
        fp.write(json.dumps(r,separators=(',',':'))+'\n')
