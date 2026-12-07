"""Test finite consequences of a proposed signed family on the entire 15-row cover."""
import base64,struct,zlib,json,hashlib,itertools
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(__file__).resolve().parent; g=SourceFileLoader('g',str(base/'project-boundary.py')).load_module()
sha=g.digest; N=2187
s=json.loads((base/'wing-short.json').read_bytes()); l=json.loads((base/'wing-long.json').read_bytes())
a=base64.b64decode(s['raw_records_base64']); b=base64.b64decode(l['records_base64'])
assert sha(a)==s['raw_sha256'] and sha(b)==l['raw_sha256']
arrows={}
for r in struct.iter_unpack('<IB9H',a):arrows[r[0]]=[p*N for p in r[6:10]]
for r in struct.iter_unpack('<IIB4HB',b):arrows[r[0]].append(r[1])
p=json.loads((base/'logic-qualified.json').read_bytes())
bm=bytearray(zlib.decompress(base64.b64decode(p['mask_zlib_base64'])))
assert sha(bm)==p['mask_sha256']
before=bytes(bm)
f=json.loads((base/'15-native-boundary.json').read_bytes()); fixed=dict(f['condition']['cells'])
rows=[(r['id'],dict(r['cells'])) for r in f['alternatives']]
original=dict(tuple(map(int,l.split()))for l in (base.parent/'classes/bare.txt').read_bytes().splitlines());original.update(fixed)
def family(k):
 d,t=divmod(k,N)
 if not t:return [d],t,[d]
 axes=sorted((g.rep[d],g.rep[g.add(d,t)],g.rep[g.add(d,g.neg[t])]))
 assert len(set(axes))==3 and axes[0]==d and d>0
 return axes,t,sorted([*axes,g.rep[t]])
def reason(keys,row,combined):
 for k in keys:
  arms,t,supp=family(k)
  for d in arms:
   if g.masked(before,N*d+t):return ('negative',k,d,t)
   if d in combined and combined[d]!=t:return ('signed',k,d,combined[d],t)
  if t:
   for h in (row,fixed):
    hit=next((d for d in supp if d in h),None)
    miss=next((d for d in arms if h.get(d)!=t),None)
    if hit is not None and miss is not None:return ('forced-host',k,hit,miss, int(h is fixed))
  for d in arms:combined[d]=t
 shorts=sorted(d for d,t in combined.items() if not t)
 sh=set(shorts)
 for i,x in enumerate(shorts):
  for y in shorts[i+1:]:
   z=g.rep[g.add(x,y)];w=g.rep[g.add(x,g.neg[y])]
   if z in sh:return ('cap',x,y,z)
   if w in sh:return ('cap',x,y,w)
 return None
cases=[]
for seed in sorted(arrows):
 axes,t,supp=family(seed)
 if any(g.masked(before,d*N+t) or (d in original and original[d]!=t) for d in axes):continue
 reached={seed};todo=[seed];path=[]
 while todo:
  k=todo.pop()
  for v in arrows.get(k,[]):
   if v not in reached:reached.add(v);todo.append(v);path.append([k,v])
 proof=[]
 for j,row in rows:
  w=reason(sorted(reached),row,{**original,**row})
  if w is None:break
  proof.append([j,w])
 if len(proof)==len(rows):
  cases.append(dict(seed=seed,arrows=path,branches=proof))
  for d in axes:z=d*N+t;bm[z//8]|=1<<(z%8)
raw=(json.dumps(cases,separators=(',',':'))+'\n').encode()
out=dict(condition='D393=1865 equivalent to original 7#1352; complete 15-case native19 cover.',before=p['mask_sha256'],inputs=[s['raw_sha256'],l['raw_sha256']],checks=len(cases)*15,additional_long_families=len(cases),signed_cells=sum(x.bit_count() for x in bm),mask_sha256=sha(bm),records_sha256=sha(raw),records_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),mask_zlib_base64=base64.b64encode(zlib.compress(bm,9)).decode())
(base/'wings-qualified.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print({k:v for k,v in out.items() if 'base64' not in k})
