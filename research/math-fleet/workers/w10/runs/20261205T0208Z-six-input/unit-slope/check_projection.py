from pathlib import Path
import gzip, json
from collections import Counter
from hashlib import sha256
from math import prod
p=Path(__file__).resolve().parent
source=p/'projection.jsonl'; binary=source.read_bytes()
census={tuple(map(int,t[1:3])):list(map(int,t[3:])) for l in (p/'full.tsv').read_text().splitlines() if (t:=l.split())[0]=='M'}
known={tuple(t['abc']) for t in json.loads((p.parent/'published/table.json').read_text())}
records=[json.loads(l) for l in binary.splitlines()]
assert len(records)==len(census)==len({tuple(r['abc']) for r in records})
counts=Counter(); five=[]; skipped=[]
for row in records:
    a,b,c=row['abc'];small=census[b,c];assert a==1
    if row['status']!='completed':skipped.append(row['abc']);continue
    points=row['marks']
    assert int(row['bound'])==10**100 and [x for x,y in points if x<=16384]==small
    assert all(prod(1+s*x for s in (a,b,c))==y*y for x,y in points)
    counts[len(points)]+=1
    if len(points)>=5:five.append(dict(abc=[a,b,c],points=points,in_published_table=(a,b,c) in known))
compressed=gzip.compress(binary,mtime=0);(p/'projection.jsonl.gz').write_bytes(compressed)
print(json.dumps(dict(ceiling='10^100',retained=len(census),completed=sum(counts.values()),skipped=skipped,histogram=dict(sorted(counts.items())),five_or_more=five,raw_sha256=sha256(binary).hexdigest(),compressed_sha256=sha256(compressed).hexdigest()),indent=2))
