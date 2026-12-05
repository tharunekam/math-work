from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import gzip,json
from math import prod
p=Path(__file__).resolve().parent
sources={};seeds={}
def add(raw,name):
    sources[name]=sha256(raw).hexdigest()
    for r in map(json.loads,raw.splitlines()):
        if r.get('status')!='completed' or len(r['marks'])!=4:continue
        abc=tuple(r['abc']);m=r['marks']
        assert all(y*y==prod(1+a*x for a in abc) for x,y in m) and m[2][0]<=32768
        if abc in seeds:assert seeds[abc]==m
        seeds[abc]=m
unit=p.parent/'unit-slope/projection.jsonl.gz'
add(gzip.decompress(unit.read_bytes()),'unit-slope/projection.jsonl.gz')
for file in sorted((p.parent/'nonunit/receipts').glob('range-*.zip')):
    with ZipFile(file) as z:
        for n in sorted(z.namelist()):
            if n.endswith('-projections.jsonl.gz'):add(gzip.decompress(z.read(n)),file.name+'/'+n)
data=[dict(abc=abc,marks=m) for abc,m in sorted(seeds.items())]
(p/'four-seeds.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
(p/'four-sources.json').write_text(json.dumps(sources,indent=2)+'\n')
print(len(data))
