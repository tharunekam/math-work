"""Apply the frozen block formula to every selected height 7..15 signed-count query."""
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
from time import perf_counter
import json
from crossing_block_series import crossing_counts
d=Path(__file__).resolve().parent
p=d.parent/'verifier/bin-certificates/small-signed-exact-queries.json'
rows=json.loads(p.read_bytes())['rows']
cells={(m,l):int(x) for m,l,x,_ in rows}
out=Counter()
start=perf_counter()
for den in range(2,max(l for m,l in cells)+2):
    for a in range(1,min(den,max(m for m,l in cells)+1)):
        if gcd(a,den)==1:
            out.update(crossing_counts(a,den,cells))
assert all(out[k]==v for k,v in cells.items())
receipt={'scope':'Independent exact integer check of the selected unrestricted small signed-count cells',
    'query_sha256':sha256(p.read_bytes()).hexdigest(),'source_sha256':sha256((d/'crossing_block_series.py').read_bytes()).hexdigest(),
    'driver_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),'cells':len(cells),'elapsed_seconds':round(perf_counter()-start,4),'failures':[]}
(d/'small-crossing-block-audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt)
