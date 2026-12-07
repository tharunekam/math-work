import json,base64,struct,zlib,hashlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(__file__).resolve().parent
g=SourceFileLoader('proj',str(base/'project-boundary.py')).load_module()
rows=json.loads((base/'15-native-boundary.json').read_bytes())
wing=json.loads((base/'wing-short.json').read_bytes()); b=base64.b64decode(wing['raw_records_base64']); assert g.digest(b)==wing['raw_sha256']
long=json.loads((base/'wing-long.json').read_bytes()); u=base64.b64decode(long['records_base64']); assert g.digest(u)==long['raw_sha256']
rules={}
for rec in struct.iter_unpack('<IB9H',b):
 k=rec[0]; rules[k]=[r*2187 for r in rec[6:10]]
for rec in struct.iter_unpack('<IIB4HB',u): rules.setdefault(rec[0],[]).append(rec[1])
orig=g.signed_families([tuple(map(int,x.split())) for x in (base.parent/'classes'/'bare.txt').read_bytes().splitlines()])
fixed=set(rows['condition']['keys'])
out=[]
for row in rows['alternatives']:
 old=sorted(orig|fixed|set(row['keys'])); make=set(old); q=list(old); edges=[]
 while q:
  a=q.pop()
  for c in rules.get(a,()):
   if c not in make: make.add(c);q.append(c); edges.append([a,c])
 out.append(dict(id=row['id'],keys=sorted(make),basis=old,derivations=edges))
print('rules',len(rules),'forced per remaining row',[(r['id'],len(r['derivations'])) for r in out])
(base/'positive-15.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
