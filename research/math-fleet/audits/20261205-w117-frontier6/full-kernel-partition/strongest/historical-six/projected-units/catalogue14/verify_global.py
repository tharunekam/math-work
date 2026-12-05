"""Replay ordered original and earlier positive RUP hints; certify the fourteen all-red limitations globally."""
from pathlib import Path
import hashlib,json,re,sys
formula,certificate=map(Path,sys.argv[1:])
proof=json.loads(certificate.read_bytes())
raw=formula.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha(raw)==proof['original_sha256'] and git(raw)==proof['original_git']
db=[tuple(map(int,l.split()[:-1])) for l in raw.decode().splitlines()[1:]]
assert len(db)==21602
count=0
for c,hs in proof['steps']:
 falsified=set(c);assert len(falsified)==len(c) and not falsified.intersection(-l for l in c)
 assert hs
 for pos,h in enumerate(hs):
  assert 1<=h<=len(db)
  row=db[h-1];assert all(-x not in falsified for x in row)
  free=[x for x in row if x not in falsified]
  if not free:assert pos==len(hs)-1;break
  assert len(free)==1 and pos<len(hs)-1
  falsified.add(-free[0])
 else:raise ValueError('missing conflict')
 count+=len(hs);db.append(tuple(c))
assert len(db)-21602==proof['step_count'] and count==proof['hints']
assert len(proof['targets'])==14
for target in proof['targets']:
 row=set(target['row']);cid=target['clause_id']
 assert all(l<0 for l in row) and 21602<cid<=len(db) and set(db[cid-1])<=row
print(json.dumps({'rows':14,'additions':len(db)-21602,'positive_hints':count,'verified':True}))
