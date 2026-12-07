"""Reconstruct two previously accepted proofs, preserving every non-comment token."""
from pathlib import Path
from hashlib import sha1,sha256
import json,sys
D=Path(__file__).resolve().parent
def blob(raw):return sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def repair(raw,expected):
 prefix, first, body=raw.partition(b'/-!')
 assert first and body.count(b'\n/-!')==expected and body.count(b'/-!')==expected
 fixed=prefix+first+body.replace(b'\n/-!',b'\n/-')
 assert len(raw)-len(fixed)==expected and fixed.count(b'/-!')==1
 return fixed
def build(area,out):
 m=json.loads((D/'manifest.json').read_bytes())
 plan=json.loads((D/'changes.json').read_bytes())
 out.mkdir(exist_ok=True)
 for k,row in m['sha256_utf8_files'].items():
  if k=='Reduction':raw=(area/'prime-gap-packet/Reduction.lean').read_bytes()
  else:
   src=(area/'prime-gap-versioned'/(k+'.lean')).read_bytes()
   assert blob(src)==plan[k]['accepted_blob']
   raw=repair(src,plan[k]['module_headers'])
  assert blob(raw)==row['git_blob'] and sha256(raw).hexdigest()==row['sha256'] and len(raw)==row['bytes']
  (out/(k+'.lean')).write_bytes(raw)
 (out/'manifest.json').write_bytes((D/'manifest.json').read_bytes())
if __name__=='__main__':build(Path(sys.argv[1]),Path(sys.argv[2]))
