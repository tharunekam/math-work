from pathlib import Path
from hashlib import sha1,sha256
import json,os,subprocess,sys
from render import HERE
root=HERE.parents[2]
def oid(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def match(src,dst,gitid=None):
 if gitid:assert oid(src)==gitid
 dst.parent.mkdir(exist_ok=True,parents=True)
 if not dst.exists():os.link(src,dst)
 assert oid(src)==oid(dst)
def go(width):
 w=HERE/f'H3-c48-flat{width}';q=w/'admission';meta=json.loads((w/'physical.json').read_text());p=q/meta['path']
 assert sha256(p.read_bytes()).hexdigest()==meta['sha256']
 pins=json.loads((HERE/'ancestors.json').read_text())
 for path,blob in pins.items():
  f=root/'new-run/signotope-siblings/H1-split'/path
  if not f.exists():f=HERE.parent/'sources'/(blob+'.lean')
  match(f,q/path,blob)
 runtime=root/'checker-runtime/oma'
 for path,oid_ in [('tools/lint.py','1de1860775096b64aa201a05483e73a5b8309d61'),('tools/large_proofs.txt','6b81caa744f8df65222a8262aace22bb90e7dd09')]:
  match(runtime/path,q/path,oid_)
 # Preserve all original catalog auxiliary indices and placeholder decisions.
 for sub in ('tools/placeholders.json',):
  if (runtime/sub).exists():match(runtime/sub,q/sub)
 for f in (runtime/'data').rglob('*'):
  if f.is_file():match(f,q/'data'/f.relative_to(runtime/'data'))
 assert oid(q/'data/catalog.json')=='a9ce8999fa8f93813d0477e74a15f82f63133996'
 cmd=['python','-I','tools/lint.py',meta['path'],'data/catalog.json']
 v=subprocess.run(cmd,cwd=q,text=True,capture_output=True)
 res=dict(command=cmd,exit=v.returncode,stdout=v.stdout,stderr=v.stderr,path=meta['path'],sha256=meta['sha256'],
  canonical='cb25c278f8ceed14e7db07860111e339a0204381',lint_blob=oid(q/'tools/lint.py'),catalog_blob=oid(q/'data/catalog.json'),
  bytes=meta['bytes'],ancestors=pins)
 (w/'static-verdict.json').write_text(json.dumps(res,indent=2)+'\n');print(v.returncode,v.stdout,v.stderr,flush=True);v.check_returncode()
if __name__=='__main__':go(int(sys.argv[1]))
