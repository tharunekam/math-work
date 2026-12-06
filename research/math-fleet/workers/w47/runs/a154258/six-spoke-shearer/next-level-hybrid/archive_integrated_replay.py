"""Stock repository replay: stage raw hybrid inputs per restore_next_raw.sh,
copy exact_pair_verify.py and compact.json from pair-factor-refinement,
and copy verify_order_bounds.py, partial-order-caps.json, rough-order-caps.json
and archive_integrated_positive.json from this directory.
Run this script in that staging directory. No free digits are used.
"""
import hashlib,json
from pathlib import Path
from fractions import Fraction
import hybrid_next_raw as h
from verify_hybrid_next_raw import verify
import exact_pair_verify as cert
import verify_order_bounds
U=(13,17,19,23,29,31)
def patch(S,m,cap):
 i=int(m==3);s=frozenset(S);v=list(h.R[s]);v[i]=min(v[i],cap);h.R[s]=tuple(v)
for (S,m),cap in cert.R.items():
 if S<=set(U):patch(S,m,cap)
for fn in ('partial-order-caps.json','rough-order-caps.json'):
 for row in json.load(open(fn)):
  if set(row['S'])<=set(U):patch(row['S'],row['m'],row['cap'])
expected=Path('archive_integrated_positive.json').read_bytes()
assert hashlib.sha256(expected).hexdigest()=='6ae94d5ef1d4af844ff76011f6d6b92acdaddfc446f5cd290688892a82c853b7'
rows=[h.solve(p,U,(),19+p) for p in (0,1)]
assert [r['minimum'] for r in rows]==['6004447/162748667','5561495/170651559']
assert sum(map(verify,rows))==50
assert (json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n').encode()==expected
print('PASS: 50 rows, 1638400 endpoints per implementation')
