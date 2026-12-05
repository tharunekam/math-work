from hashlib import sha256
from pathlib import Path
import json
from math import gcd
BASE=Path(__file__).resolve().parent
raw=(BASE.parent/'published/table.json').read_bytes()
rows=json.loads(raw)
pool=set()
sets=[]
for row in rows:
    abc=row['abc']
    marks=[x for x,_ in row['marks']]
    assert len(marks)==5 and marks==sorted(set(marks))
    for a in abc:
        pool.update(z for z in (a-1,a,a+1) if z>0)
    pool.update(x for x in marks if x<=10**9)
    extra=sorted({t for p,q in zip(marks,marks[1:]) for t in (q-p,gcd(q,p)) if t not in marks})
    sets.append(dict(abc=abc,marks=marks,additional=extra))
spec=dict(upper=1_000_000,shared_sparse_pool=sorted(pool),published_table_sha256=sha256(raw).hexdigest(),rows=sets)
(BASE/'input.json').write_text(json.dumps(spec,indent=2)+'\n')
