"""A154258 W47 21/22 conditional census replay.
Stage the immutable 20/21 inputs with stage_archive_next.sh, copy this
script into the staged directory, then run it with Python 3 + numpy.
The local recurrence/partition and independent expanded-matching checks
passed on the archived-input implementation. This raw-source replay must
match every SHA256 before claiming equivalence; not yet hosted-tested.
"""
from archive_next_raw_replay import h, verify
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path
from fractions import Fraction
import hashlib,json,sys
HASHES={
 'archive-21-22-census.json':'46ab1c860d6b5ada012dac3281a34932467492555107b5dac083b97da004c7f4',
 'hybrid-21-22-0-12.json':'ad224797b56a33829ff25e26506cb6b611c7effb945835a522505e7a11716579',
 'hybrid-21-22-12-20.json':'dc00ebb8720d809dd692ce33c581b2f8ad46f8501e97961667399aadec299b51',
 'hybrid-21-22-20-32.json':'4e31b486286717c2acbd335ecd811f4227ddb4ba02eb935c859256c314535def',
 'hybrid-21-22-32-45.json':'a13e82e71f0bc8a4e00c7c76515ea6ada62ba8fd54008a0780f346e0db514577',
 'triple-free-21-22.json':'4fcdba612b44aad57bda950d9e0eb04ea6ef4ddb5476c9284ccfaa53343e90f2'
}
def save(fn,rows):
 data=(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n').encode()
 assert hashlib.sha256(data).hexdigest()==HASHES[fn],fn
 Path(fn).write_bytes(data)
def checked(p,u,F):
 r=h.solve(p,u,F,21+p)
 return r
def fixed(t):
 p,u=t
 return checked(p,u,())
def task(item):
 p,u,prior=item
 qs=[q for q in [11,31,19,13,7,17,23,29] if q in u]
 fs=[prior] if prior else []
 fs += [(q,) for q in qs if (q,) not in fs]
 fs += [tuple(sorted(t)) for t in combinations(qs,2) if tuple(sorted(t)) not in fs]
 best=None
 for F in fs:
  r=checked(p,u,F)
  if best is None or Fraction(r['minimum'])>Fraction(best['minimum']):best=r
  if Fraction(r['minimum'])>0:break
 return best
def triple(prior):
 p=prior['parity'];u=tuple(prior['U']);F0=set(prior['free']);best=prior
 for F in sorted(combinations(u,3),key=lambda F:(-len(F0&set(F)),F)):
  r=checked(p,u,F)
  if Fraction(r['minimum'])>Fraction(best['minimum']):best=r
  if Fraction(r['minimum'])>0:break
 return best
def replay(r):
 return verify(r)
if __name__=='__main__':
 with ProcessPoolExecutor(4) as ex:
  a=list(ex.map(fixed,[(p,u) for p in (0,1) for u in combinations(h.V,6)]))
  assert len(a)==56
  save('archive-21-22-census.json',a)
  prior={(r['parity'],tuple(r['U'])):tuple(r['free']) for r in json.load(open('archive-next-hybrid-positive.json'))}
  targets=[(r['parity'],tuple(r['U']),prior.get((r['parity'],tuple(r['U'])),())) for r in a if Fraction(r['minimum'])<=0]
  assert len(targets)==45
  out=[]
  for start,end in [(0,12),(12,20),(20,32),(32,45)]:
   rows=list(ex.map(task,targets[start:end]))
   save(f'hybrid-21-22-{start}-{end}.json',rows);out.extend(rows)
  # Local diagnostic consumed serialized records (lists instead of tuples).
  neg=[r for r in json.loads(json.dumps(out)) if Fraction(r['minimum'])<=0]
  assert len(neg)==9
  tri=list(ex.map(triple,neg));save('triple-free-21-22.json',tri)
  assert sum(ex.map(replay,a))==1553
  assert sum(ex.map(replay,out))==760
  assert sum(ex.map(replay,tri))==40
  assert [sum(r['parity']==p and Fraction(r['minimum'])>0 for r in a+out) for p in (0,1)]==[26,21]
 print('PASS: checksum-matched tables, 2353 loss rows, 77103104 endpoints per method; 26/28 even at 21, 21/28 odd at 22. Root OPEN.')
