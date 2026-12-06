"""Raw-incidence replay of five additional positive cases.
Stage existing hybrid inputs with restore_next_raw.sh; copy this directory's
partial/rough-order-caps.json, verify_order_bounds.py, partial-order-positive.json.
"""
import json, hashlib
from pathlib import Path
from fractions import Fraction
import hybrid_next_raw as h
from verify_hybrid_next_raw import verify
from final_pair_ecm import ROWS,patch_hybrid
import verify_order_bounds
for S,m,old,new,P in ROWS:
 s=frozenset(S);i=int(m==3);v=list(h.R[s]);assert v[i]==new;v[i]=old;h.R[s]=tuple(v)
patch_hybrid(h)
for row in json.load(open('partial-order-caps.json')):
 s=frozenset(row['S']);i=int(row['m']==3);v=list(h.R[s]);v[i]=min(v[i],row['cap']);h.R[s]=tuple(v)
expected=Path('partial-order-positive.json').read_bytes()
assert hashlib.sha256(expected).hexdigest()=='50406eb6454d4ab98570b45ea5e72fc4370988263be2597e8405d64df5129193'
n=0;out=[]
for t in json.loads(expected):
 r=h.solve(t['parity'],tuple(t['U']),tuple(t['free']),t['k'])
 assert Fraction(r['minimum'])>0
 n+=verify(r);out.append(r)
assert n==16 and len(out)==5
assert (json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()==expected
print(n,n*32768)
