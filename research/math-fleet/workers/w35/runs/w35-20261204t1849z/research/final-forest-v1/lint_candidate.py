"""Run the unmodified upstream linter from a clean temporary root with pinned dependencies."""
from pathlib import Path
import tempfile,shutil,subprocess,hashlib,json,os,datetime
D=Path(__file__).resolve().parent
W=D.parent;C=W.parent/'runtime/checker'
M=json.loads((D/'assembly.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def git(*args):
 return subprocess.check_output(['git','-C',str(C),*args],env={**os.environ,'GIT_ALLOW_PROTOCOL':''}).decode().strip()
assert git('rev-parse','HEAD')==M['checker']
def pin(path,data):
 r=git('ls-tree','HEAD','--',path)
 assert r and r.split('\t')[1]==path,path
 h=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
 assert r.split()[2]==h,path
 return h
path=M['submission_path']; now=datetime.datetime.now(datetime.timezone.utc).isoformat()
with tempfile.TemporaryDirectory(prefix='lint-',dir=D) as temp:
 t=Path(temp);(t/'proofs').mkdir();(t/'reductions').mkdir()
 source=(D/path).read_bytes();assert sha(source)==M['sha256']
 (t/path).write_bytes(source)
 deps=[]
 for f in sorted((W/'ancestors').glob('*.lean')):
  base=f.stem
  if not M['target'].startswith(base+'.H'): continue
  name='reductions/'+f.name;b=f.read_bytes();h=pin(name,b)
  (t/name).write_bytes(b);deps.append({'path':name,'blob':h,'sha256':sha(b)})
 assert deps
 script=C/'tools/lint.py';scriptb=script.read_bytes();sblob=pin('tools/lint.py',scriptb)
 catalog=C/'data/catalog.json';catb=catalog.read_bytes();cblob=pin('data/catalog.json',catb)
 cmd=['python3','-I',str(script),path,str(catalog)]
 result=subprocess.run(cmd,cwd=t,capture_output=True)
 (D/'lint.stdout.json').write_bytes(result.stdout);(D/'lint.stderr.log').write_bytes(result.stderr)
 parsed=json.loads(result.stdout)
 receipt={'scope':'actual unmodified upstream static gate, not a Lean compile','started_utc':now,'checker':M['checker'],
 'command':cmd,'cwd':'isolated transient root with exact proof and canonical reduction tree','source_sha256':M['sha256'],
 'lint_blob':sblob,'catalog_blob':cblob,'prerequisites':deps,'exit_code':result.returncode,
 'stdout_sha256':sha(result.stdout),'stderr_sha256':sha(result.stderr),'verdict':parsed,'official_checked':False,'target_complete':False}
 (D/'lint-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps(parsed));raise SystemExit(result.returncode)
