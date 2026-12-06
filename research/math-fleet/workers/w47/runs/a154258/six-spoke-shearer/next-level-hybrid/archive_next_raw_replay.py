"""Repository replay of all new 20/21 cases; no historical allocation repeat.
Stage prerequisites with stage_archive_next.sh, then run this in the output dir.
"""
import hashlib,json
from pathlib import Path
from itertools import combinations
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
import hybrid_next_raw as h
from verify_archive_next_raw_sorted import verify
from final_pair_ecm import ROWS,patch_hybrid
import exact_pair_verify as cert
import verify_order_bounds
for S,m,old,new,P in ROWS:
 s=frozenset(S);i=int(m==3);v=list(h.R[s]);assert v[i]==new;v[i]=old;h.R[s]=tuple(v)
patch_hybrid(h)
def patch(S,m,cap):
 s=frozenset(S);i=int(m==3);v=list(h.R[s]);v[i]=min(v[i],cap);h.R[s]=tuple(v)
for (S,m),cap in cert.R.items():patch(S,m,cap)
for fn in ('partial-order-caps.json','rough-order-caps.json'):
 for row in json.load(open(fn)):patch(row['S'],row['m'],row['cap'])
def replay(t):
 r=h.solve(t['parity'],tuple(t['U']),tuple(t['free']),t['k'])
 assert r=={**t,'U':tuple(t['U']),'free':tuple(t['free']),'rows':[dict(x,loss=tuple(x['loss'])) for x in t['rows']]} or json.loads(json.dumps(r))==t
 return verify(r)
if __name__=='__main__':
 fs=[('archive-next-census.json','9331cb1a1f99fa7dbfd0dcfec43bf10abac4112ae588eead866d4e2cd030d295',56),('archive-next-hybrid-positive.json','acaf1a5f5099f8b1b1133778c994d959af2e63fe1f7c3f63fd12e237a39e7d21',5)]
 rows=[]
 for fn,sha,n in fs:
  b=Path(fn).read_bytes();assert hashlib.sha256(b).hexdigest()==sha
  t=json.loads(b);assert len(t)==n;rows.extend(t)
 assert {(r['parity'],tuple(r['U'])) for r in rows if Fraction(r['minimum'])>0}=={(p,u) for p in (0,1) for u in combinations(h.V,6)}
 with ProcessPoolExecutor(4) as ex:n=sum(ex.map(replay,rows))
 assert n==1677
 print('PASS: 1677 rows; 54951936 endpoints per method')
