"""Replay adaptive free-digit conditional incidence; stage_archive_next.sh first.
Copy archive-incidence-21.json, refine-archive-incidence-final-21-22.json,
adaptive-21-22.json and this file into staging. Not a root proof.
"""
from archive_next_raw_replay import h, verify
from itertools import combinations,product
from fractions import Fraction
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import json,hashlib
def read(name,sha):
 b=Path(name).read_bytes()
 assert hashlib.sha256(b).hexdigest()==sha,name
 return json.loads(b)
for r in read('archive-incidence-21.json','7c2709c85cf3d8d0c5cb99161248bd1965cf10bf1708dc4e5f0cc5ffe9c6584e'):
 S=tuple(r['S']);seen={a[0] for a in h.J.get(S,[])}
 assert not any(a[0] in seen for a in r['rows'])
 h.J.setdefault(S,[]).extend(r['rows'])
def scenarios(p,u):
 T=tuple(q for q in u if q in ({7,13,19,23,29} if p==0 else {7,13,29}))
 return T,[(b,c,s) for b,c in ([(0,3)] if p==0 else [(1,4),(2,5)]) for s in product(*(sorted(h.C[q,b,c]) for q in T))]
def evaluate(rec,T,s):
 idx=[j for j,q in enumerate(T) if q not in rec['free']]
 allowed={tuple(v) for i in (0,1) for v in product(*(h.opts[s[j][i]] for j in idx))}
 vals=[Fraction(x['survive'],x['N']) for x in rec['rows'] if tuple(x['loss']) in allowed]
 return max(vals) if vals else None
def replay(r):
 p=r['parity'];u=tuple(r['U']);T,full=scenarios(p,u)
 n=0
 for a in r['records']:
  z=h.solve(p,u,tuple(a['free']),21+p)
  assert json.loads(json.dumps(z))==a
  n+=verify(a)
 missing=[];values=[]
 for b,c,s in full:
  vals=[x for a in r['records'] if (x:=evaluate(a,T,s)) is not None]
  assert vals
  v=max(vals);values.append(v)
  if v<=0:missing.append([b,c,s,str(v)])
 assert json.loads(json.dumps(missing))==r['unresolved']
 assert sum(x>0 for x in values)==r['positive']
 assert len(values)==r['full_count'] and str(min(values))==r['minimum']
 return n
if __name__=='__main__':
 rows=read('adaptive-21-22.json','4a2c2264a6b6ebd919ff16e8b6e601823e75a77cc84b06d124b4fb549644bc29')
 assert len(rows)==3
 assert [r['positive'] for r in rows]==[804,46,46]
 assert sum(map(replay,rows))==81
 print('PASS: 81 selected loss rows; 2654208 endpoints per method; 896/980 distinct orientation scenarios certified.')
