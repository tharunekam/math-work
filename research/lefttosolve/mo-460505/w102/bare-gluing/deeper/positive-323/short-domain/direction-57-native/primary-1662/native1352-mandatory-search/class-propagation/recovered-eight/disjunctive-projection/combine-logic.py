"""Cross 15 certified native cases with a separately replayable signed-clause index."""
import json,base64,hashlib,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(__file__).resolve().parent
g=SourceFileLoader('g',str(base/'project-boundary.py')).load_module()
data=json.loads((base/'15-native-boundary.json').read_bytes())
rows={r['id']:dict(r['cells']) for r in data['alternatives']}
fixed=dict(data['condition']['cells'])
p=json.loads((base/'all-four.json').read_bytes())
old=zlib.decompress(base64.b64decode(p['raw_bitmask_zlib_base64']));new=bytearray(old)
assert g.digest(old)==p['after_sha256']
clauses=json.loads((base/'native-logic15.json').read_bytes());parents=clauses['parents']
positive=json.loads((base/'positive-15.json').read_bytes()); by={r['id']:set(r['keys']) for r in positive}
original=dict(tuple(map(int,l.split())) for l in (base.parent/'classes'/'bare.txt').read_bytes().splitlines())
original.update(fixed); shorts={d for d,t in original.items() if not t}; assert len(shorts)==5
cases=[]
for q in clauses['records']:
 k=q['k']; d,t=divmod(k,2187)
 if t:
  arms=sorted([g.rep[d],g.rep[g.add(d,t)],g.rep[g.add(d,g.neg[t])]])
  assert len(set(arms))==3 and arms[0]==d and d>0
  support=sorted([*arms,g.rep[t]])
 else: arms=[d];support=[d]
 if any(g.masked(old,u*2187+t) or (u in original and original[u]!=t) for u in arms):continue
 proofs=[]
 for pos,r in enumerate(parents):
  row=rows[r]; known=by[r]
  witness=next((x for x in q['units'] if (x['rows']>>pos)&1),None)
  if witness:
   assert k in witness['clause'] and all(a in known for a in witness['clause'] if a!=k)
   proofs.append([r,'clause',witness['source_ordinal'],witness['clause']]);continue
  c=next((u for u in arms if u in row and row[u]!=t),None)
  if c is not None: proofs.append([r,'signed',c,row[c]]);continue
  if t:
   h=next((u for u in support if u in row),None)
   missing=next((u for u in arms if row.get(u)!=t),None)
   if h is not None and missing is not None: proofs.append([r,'forced-host',h,missing]);continue
  else:
   pts=shorts|{u for u,v in row.items() if not v}
   pair=next(((x,y) for x in sorted(pts) for y in sorted(pts) if x<y and d in [g.rep[g.add(x,y)],g.rep[g.add(x,g.neg[y])]]),None)
   if pair is not None: proofs.append([r,'cap',*pair]);continue
  break
 if len(proofs)!=len(parents):continue
 for u in arms: idx=u*2187+t;new[idx//8]|=1<<(idx%8)
 cases.append(dict(key=k,arms=arms,support=support,proofs=proofs))
payload=(json.dumps(cases,separators=(',',':'))+'\n').encode()
out=dict(condition='Original 7#1352, equivalent to D393=1865 on bare specimen 323.',baseline=p['after_sha256'],families=len(cases),shorts=sum(x['key']%2187==0 for x in cases),rows=len(parents),scanned_primitive_and_derived_clauses=clauses['stream_total'],all_clause=sum(all(w[1]=='clause' for w in x['proofs']) for x in cases),signed_cells=sum(x.bit_count() for x in new),mask_sha256=g.digest(new),records_sha256=g.digest(payload),records_zlib_base64=base64.b64encode(zlib.compress(payload,9)).decode(),mask_zlib_base64=base64.b64encode(zlib.compress(new,9)).decode())
(base/'logic-qualified.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print({k:v for k,v in out.items() if 'base64' not in k});print([(x['key'],x['arms']) for x in cases[:10]])
