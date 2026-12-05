"""Validate coverage and summarize the all-parameter generic-section ledgers."""
from itertools import product
from pathlib import Path
import base64, gzip, hashlib, json, sys
root=Path(__file__).resolve().parent
radius=int(sys.argv[1]);catalog={}
for f in sorted(root.glob(f'new-shell-{radius}-*.jsonl')):
    for row in map(json.loads,f.read_text().splitlines()):
        key=tuple(row['coefficients']);assert key not in catalog;catalog[key]=row
expected={v+(e,) for v in product(range(-radius,radius+1),repeat=3) if v>(0,0,0) and max(map(abs,v))==radius for e in range(4)}
assert set(catalog)==expected,(len(catalog),len(expected))
text=''.join(json.dumps(catalog[k],separators=(',',':'))+'\n' for k in sorted(catalog)).encode(); compressed=gzip.compress(text,mtime=0)
(root/f'exact-shell-{radius}.jsonl.gz.b64').write_text(base64.b64encode(compressed).decode()+'\n')
rows=list(catalog.values());S=dict(radius=radius,sections=len(rows),regular=sum(bool(r.get('regular')) for r in rows),finite_specializations=sum(r.get('points_checked',0) for r in rows),positive=[dict(word=r['coefficients'],hits=r['positive']) for r in rows if r.get('positive')],max_parameter_bound=max(int(r.get('bound',0)) for r in rows),plain_sha256=hashlib.sha256(text).hexdigest(),gzip_sha256=hashlib.sha256(compressed).hexdigest());(root/f'exact-shell-{radius}.json').write_text(json.dumps(S,indent=2)+'\n');print(json.dumps(S))
