"""Run the pinned upstream static gate against the hypothetical endpoint reduction and its generated files."""
from pathlib import Path
from hashlib import sha1,sha256
import os,json,sys,subprocess
from render_endpoints import N,OUT,R,KEYS
def blob(f):
 b=f.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def main(area):
 q=OUT/('admission-'+area);q.mkdir(exist_ok=True);fromdir=N/'H3-c48-flat8/admission'
 for sub in ['tools','data','reductions']:
  for f in (fromdir/sub).iterdir():
   if not f.is_file():continue
   p=q/sub/f.name;p.parent.mkdir(parents=True,exist_ok=True)
   if not p.exists():os.link(f,p)
   assert blob(p)==blob(f)
 red=OUT/'reductions'/(R+'.lean');rp=q/'reductions'/red.name
 if not rp.exists():os.link(red,rp)
 assert blob(red)==blob(rp)
 paths=[rp]+sorted((OUT/area/'proofs').glob('*.lean'))
 for f in paths:
  rel='reductions/'+f.name if f==rp else 'proofs/'+f.name
  if f!=rp:
   p=q/rel;p.parent.mkdir(exist_ok=True)
   if not p.exists():os.link(f,p)
   elif blob(p)!=blob(f):p.unlink();os.link(f,p)
  cmd=[sys.executable,'tools/lint.py',rel,'data/catalog.json'];v=subprocess.run(cmd,cwd=q,capture_output=True,text=True)
  r={'path':rel,'source_sha256':sha256(f.read_bytes()).hexdigest(),'bytes':f.stat().st_size,'exit':v.returncode,'stdout':v.stdout,'stderr':v.stderr,'lint_git_blob':blob(q/'tools/lint.py'),'canonical_inputs':json.loads((N/'ancestors.json').read_text()),'hypothetical_reduction_sha256':sha256(red.read_bytes()).hexdigest()}
  report=q/(f.stem+'.lint.json');report.write_text(json.dumps(r,indent=2)+'\n');print(rel,v.returncode,(v.stdout+v.stderr)[-420:],flush=True)
if __name__=='__main__':main(sys.argv[1])

