"""Load all archived native tapes and keep the three data-bound ordinary Lean pilots."""
from pathlib import Path
import hashlib, io, json, lzma, tarfile, sys
code=Path(sys.argv[1]);output=Path(sys.argv[2])
raw=b''.join(p.read_bytes() for p in sorted((code/'all-native-7256').glob('part-*')))
assert hashlib.sha256(raw).hexdigest()=='d34e2d2dfea261990911eb44c01e1aa66467d4da055cde86a6aa52f3e8c81d2c'
data=lzma.decompress(raw)
members=[]
if data[:1] in [b'[',b'{']: members=[('root',data)]
else:
 with tarfile.open(fileobj=io.BytesIO(data)) as f:
  for t in f:
   if t.isfile():
    b=f.extractfile(t).read()
    if b[:1] in [b'[',b'{']:members.append((t.name,b))
records={}
for name,field in members:
 try:p=json.loads(field)
 except (ValueError,UnicodeDecodeError):continue
 def visit(v):
  if isinstance(v,dict):
   if set(['pattern','tree','i','ok'])<=v.keys():
    if v['i'] in records:assert records[v['i']]==v
    records[v['i']]=v
   else:
    for key in ('cases','records','output','entries','data'):
     if key in v:visit(v[key])
  elif isinstance(v,list):
   for child in v:
    if isinstance(child,(dict,list)):visit(child)
 visit(p)
print('data members', [p[0] for p in members], 'indexed',len(records))
assert all(k in records for k in [0,22,5767])
output.write_text(json.dumps([records[k] for k in [0,22,5767]],separators=(',',':')))
