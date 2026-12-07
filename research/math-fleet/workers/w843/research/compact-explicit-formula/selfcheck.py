"""Prepare and lint a clean two-file packet containing the accepted prerequisite and compact H1."""
from pathlib import Path
from hashlib import sha256,sha1
from tempfile import TemporaryDirectory
import json,shutil,subprocess,sys
D=Path(__file__).resolve().parent
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def stage(src,out):
 out.mkdir(exist_ok=True);m=json.loads((D/'manifest.json').read_bytes())
 for k,row in m['sha256_utf8_files'].items():
  raw=((D/'H1.lean')if k=='H1'else src/'prime-gap-packet/Reduction.lean').read_bytes()
  assert len(raw)==row['bytes'] and blob(raw)==row['git_blob'] and sha256(raw).hexdigest()==row['sha256']
  (out/(k+'.lean')).write_bytes(raw)
 (out/'manifest.json').write_bytes((D/'manifest.json').read_bytes())
if __name__=='__main__' and len(sys.argv)>1:
 stage(Path(sys.argv[1]),Path(sys.argv[2]))
elif __name__=='__main__':
 p=D.parent;can=p.parent/'canonical.git';m=json.loads((p/'pair-comments/manifest.json').read_bytes())
 h=(D/'H1.lean').read_bytes();row=json.loads((p/'h1-repair/manifest.json').read_bytes())['sha256_utf8_files']['H1']
 row.update(bytes=len(h),git_blob=blob(h),sha256=sha256(h).hexdigest())
 m['sha256_utf8_files']={'Reduction':m['sha256_utf8_files']['Reduction'],'H1':row}
 m['status']='The published explicit-formula source has been restricted to its transitive namespace dependencies. Pinned stock compilation is pending.'
 (D/'manifest.json').write_text(json.dumps(m,indent=2)+'\n');stage(p/'unified/original',D/'stage')
 template=(p/'pair-comments/w843-pair-comments.yml').read_text().replace('W843 stock recheck of both exponent-pair proofs with ordinary section comments','Check the compact explicit-formula proof for the five-eighths prime-gap endpoint').replace('w843-pair-comments','w843-compact-perron').replace('shorter-pair-docs','compact-explicit-formula').replace('$sources/compact-explicit-formula/assemble.py','$sources/compact-explicit-formula/selfcheck.py').replace('member: [H2, H3]','member: [H1]')
 (D/'w843-compact-perron.yml').write_text(template)
 with TemporaryDirectory(dir=D)as tmp:
  co=Path(tmp)/'canonical';out=D/'lint';out.mkdir(exist_ok=True)
  def git(repo,*args):return subprocess.check_output(['git','-C',str(repo),*args])
  try:
   git(can,'worktree','add','--quiet','--no-checkout','--detach',str(co),m['base'])
   pat='/tools/lint.py\n/tools/large_proofs.txt\n/data/catalog.json\n/data/extra.json\n/data/placeholders.json\n/reductions/Erdos687.erdos_687.parts.iii.R3.lean\n/reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.lean\n'
   subprocess.run(['git','-C',co,'sparse-checkout','set','--no-cone','--stdin'],input=pat.encode(),check=True);git(co,'checkout','--quiet',m['base'])
   subprocess.run([sys.executable,'-I',p/'unified/prepare.py',D/'stage',co,out],check=True)
  finally:
   if co.exists():git(can,'worktree','remove','--force',str(co))
