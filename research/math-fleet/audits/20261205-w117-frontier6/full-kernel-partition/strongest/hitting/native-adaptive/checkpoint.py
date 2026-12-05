"""Build reversible, content-addressed chunks of independently replayed source tapes for publication."""
from pathlib import Path
import hashlib,json,sys
base=Path(__file__).resolve().parent;folder=base/sys.argv[1];dest=Path(sys.argv[2]).resolve();dest.mkdir(parents=True,exist_ok=True);selected=sys.argv[3:]
h=lambda b:hashlib.sha256(b).hexdigest();git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest();index={}
for name in selected:
 p=folder/name;raw=p.read_bytes()
 if len(raw)>440000:
  names=[]
  for n,k in enumerate(range(0,len(raw),430000)):
   part=name+'.part'+str(n);q=raw[k:k+430000];(dest/part).write_bytes(q);names.append(dict(file=part,sha256=h(q),git=git(q),bytes=len(q)))
 else:
  (dest/name).write_bytes(raw);names=[dict(file=name,sha256=h(raw),git=git(raw),bytes=len(raw))]
 index[name]=dict(bytes=len(raw),sha256=h(raw),git=git(raw),parts=names)
(dest/'manifest.json').write_text(json.dumps(index,indent=2)+'\n')
