"""Reconstruct/check the new 21/22 and partial 22/23 raw certificates.
Stage prior inputs with stage.sh first; run this file in the staging directory.
The direct local replays passed; this combined staging entry point is new.
"""
from archive_next_raw_replay import h, verify
from pathlib import Path
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from collections import defaultdict
import json,hashlib,importlib.util,sys
def load(n,sha=None):
 b=Path(n).read_bytes()
 if sha:assert hashlib.sha256(b).hexdigest()==sha,n
 return json.loads(b)
def save(n,rows,sha):
 b=(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n').encode()
 assert hashlib.sha256(b).hexdigest()==sha,n
 Path(n).write_bytes(b)
def solve(p,u,F,k):
 return h.solve(p,u,F,k)
def add_incidence(rows):
 for r in rows:
  S=tuple(r['S']);seen={a[0] for a in h.J.get(S,[])}
  assert not any(a[0] in seen for a in r['rows'])
  h.J.setdefault(S,[]).extend(r['rows'])
def check(r):
 z=solve(r['parity'],tuple(r['U']),tuple(r['free']),r['k'])
 assert json.loads(json.dumps(z))==r
 return verify(r)
def inherited(item):
 (p,u),rs=item;rs.sort(key=lambda r:Fraction(r['minimum']),reverse=True)
 fs=list(dict.fromkeys(tuple(r['free']) for r in rs));best=None
 for F in fs:
  r=solve(p,u,F,22+p)
  if best is None or Fraction(r['minimum'])>Fraction(best['minimum']):best=r
  if Fraction(r['minimum'])>0:break
 return best
def hybrid(old):
 p=old['parity'];u=tuple(old['U']);F0=tuple(old['free']);qs=[q for q in [11,31,19,13,7,17,23,29] if q in u];best=None
 for F in [F0]+[tuple(sorted(f)) for n in (1,2) for f in combinations(qs,n) if tuple(sorted(f))!=F0]:
  r=solve(p,u,F,22+p)
  if best is None or Fraction(r['minimum'])>Fraction(best['minimum']):best=r
  if Fraction(r['minimum'])>0:break
 return best
if __name__=='__main__':
 add_incidence(load('archive-incidence-21.json','7c2709c85cf3d8d0c5cb99161248bd1965cf10bf1708dc4e5f0cc5ffe9c6584e'))
 for r in load('extend-bounds.json','ea0c72099dd25e38a728d974fe1db08acb34873d10b2941dca33b057af753676'):
  S=frozenset(r['S']);i=int(r['m']==3);v=list(h.R[S]);assert v[i]==r['old'];v[i]=min(v[i],r['bound']);h.R[S]=tuple(v)
 closes=load('extended-frontier.json','dd47048c6c9b154b5e6070e31483d6c7cb6ac010a596feb9a9174d12db8c0f5c')
 assert sum(map(check,closes))==7 and all(Fraction(r['minimum'])>0 for r in closes)
 d=defaultdict(list)
 for name in ['archive-21-22-census.json','hybrid-21-22-0-12.json','hybrid-21-22-12-20.json','hybrid-21-22-20-32.json','hybrid-21-22-32-45.json','refine-archive-incidence-final-21-22.json','extended-frontier.json']:
  for r in load(name):d[r['parity'],tuple(r['U'])].append(r)
 assert len(d)==56 and all(any(Fraction(r['minimum'])>0 for r in rows) for rows in d.values())
 with ProcessPoolExecutor(4) as ex:
  out=list(ex.map(inherited,sorted(d.items())))
  save('next-22-23-inherited.json',out,'5e920f9b3d59d433f9fb687a778fbc641ab5ee6c46764c600a4ff8689dceac14')
  assert sum(ex.map(verify,out))==1049
 assert [sum(Fraction(r['minimum'])>0 and r['parity']==p for r in out) for p in (0,1)]==[3,3]
 new=load('new-prime-incidence.json','48eaf046dc413b45d2f4e4ea854c428cde6c1add2d1b72bdd1d8bc05ae76d970')
 add_incidence(new)
 targets=[r for r in out if Fraction(r['minimum'])<=0];assert len(targets)==50
 with ProcessPoolExecutor(4) as ex:
  extra=list(ex.map(hybrid,targets[:13]))
  save('next-22-23-hybrid-0-13.json',extra,'35ed34c297f4ac4c9df2a36a9296eec10df1271350d425c450f579ff4aec9df5')
  assert sum(ex.map(verify,extra))==344
 assert sum(Fraction(r['minimum'])>0 for r in extra)==12
 print('PASS: 21/22 uniform; 22/23 partial 15/28 and 3/28.')
