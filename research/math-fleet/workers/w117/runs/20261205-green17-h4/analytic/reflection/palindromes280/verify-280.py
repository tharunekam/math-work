"""Replay every positive hint against the independent, uncompressed 280-cell input."""
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).parent
out=Path(sys.argv[1])
def cell(v):return 1+min(v,279-v)
raw=[]
for k,sign in [(3,-1),(17,1)]:
 for d in range(1,280):
  for a in range(280-(k-1)*d):
   raw.append(tuple(dict.fromkeys(sign*cell(a+j*d) for j in range(k))))
assert len(raw)==21772
authenticated=json.loads((here/'selection.json').read_text())['certificates']
for i in range(9):
 data=(out/f'Pure280Case{i}.lrat').read_bytes()
 doc=json.loads((out/f'Pure280Case{i}.json').read_text())
 assert doc==authenticated[i]
 assert hashlib.sha256(data).hexdigest()==doc['rawLratSHA256']
 hint_count=0;steps=0;db=[None,*raw,(132+i,)]
 for line in data.splitlines():
  row=list(map(int,line.split()));end=row.index(0,1);clause=row[1:end];hints=row[end+1:-1]
  assert row[0]==len(db) and row[-1]==0 and hints
  false=set(clause)
  for j,h in enumerate(hints):
   assert 0<h<len(db)
   reason=db[h]
   assert all(-x not in false for x in reason)
   remain=[x for x in reason if x not in false]
   if j+1==len(hints): assert not remain
   else: assert len(remain)==1;false.add(-remain[0])
  db.append(clause);steps+=1;hint_count+=len(hints)
 assert not db[-1] and steps==doc['steps'] and hint_count==doc['positiveHints']
 print(i,steps,hint_count,doc['rawLratSHA256'])
