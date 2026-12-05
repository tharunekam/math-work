"""Decode saved decision forests after binding each pattern to its exact census and reflection."""
from pathlib import Path
import hashlib,json,sys
source,proofs,out=map(Path,sys.argv[1:4])
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='93627c7fc5d2b74d87dfccd42ca2be02b1a5ec166ab07589053a3f5cabc51728'
xs=[tuple(map(int,r.split())) for r in raw.decode().splitlines()]
ps=sorted(set(xs)|{tuple(138-i for i in reversed(x)) for x in xs})
assert len(ps)==7256
def serial(t,o):
 if isinstance(t,list):u=t;split=0
 else:u=t['u'];split=t['b']
 print(len(u),*u,split,file=o)
 if split:serial(t['p'],o);serial(t['m'],o)
with out.open('w') as o:
 print(len(ps),file=o)
 k=0
 for g in range(61):
  for x,t in json.loads((proofs/('piece-%02d.json'%g)).read_text()):
   assert tuple(x)==ps[k]
   print(k,*x,file=o);serial(t,o);k+=1
 assert k==len(ps)
