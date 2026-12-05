"""Replay strictly positive LRAT against the independently generated, raw reflected 278-cell problem."""
from pathlib import Path
import hashlib,json,sys
out=Path(sys.argv[1])
expected=json.loads((Path(__file__).parent/'nine-LRAT.json').read_text())
def fold(x): return 1+min(x,277-x)
rows=[]
for length,polarity in [(3,-1),(17,1)]:
 for d in range(1,278):
  for a in range(278-(length-1)*d):
   rows.append(tuple(dict.fromkeys(polarity*fold(a+j*d) for j in range(length))))
for d in range(1,140):rows.append(tuple(dict.fromkeys([-fold(278-2*d),-fold(278-d)])))
rows.extend([(-fold(277),),(-fold(276),),tuple(fold(i) for i in range(261,276))])
assert len(rows)==21602
for case in expected:
 i=case['case'];fn=out/f'MirrorCase{i}.lrat';data=fn.read_bytes()
 assert len(data)==case['rawLratBytes'] and hashlib.sha256(data).hexdigest()==case['rawLratSHA256']
 db=[None,*rows,(131+i,)];hints=0;count=0
 for ln in data.splitlines():
  xs=list(map(int,ln.split()));n=xs[0];sep=xs.index(0,1);cl=xs[1:sep];hs=xs[sep+1:-1]
  assert xs[-1]==0 and n==len(db) and hs
  false=set(cl)
  for j,h in enumerate(hs):
   assert h>0 and h<n and all(-l not in false for l in db[h])
   free=[l for l in db[h] if l not in false]
   if j+1==len(hs):assert not free
   else: assert len(free)==1;false.add(-free[0])
  db.append(cl);hints+=len(hs);count+=1
 assert not db[-1] and count==case['steps'] and hints==case['positiveHints']
 print('verified',case['red'],count,hints,case['rawLratSHA256'])
