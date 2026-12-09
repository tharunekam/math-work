"""Run upstream lint at the recorded canonical snapshot with exact input blob validation."""
import concurrent.futures,datetime,hashlib,json,os,shutil,subprocess,sys,tempfile,urllib.request
from pathlib import Path

receipt_path, candidate, output = map(Path, sys.argv[1:])
baseline=json.loads(receipt_path.read_bytes())
canonical=baseline['canonical']; dest=Path(tempfile.mkdtemp(prefix='caf-e107-struct-lint-'))
bases=[Path(p) for p in os.environ.get('E107_LINT_CACHES','').split(os.pathsep) if p]
def hash_blob(data):
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
def stage(item):
 path,expected=item
 target=dest/path;target.parent.mkdir(parents=True,exist_ok=True)
 for local in bases:
  src=local/path
  if src.is_file():
   b=src.read_bytes()
   if hashlib.sha256(b).hexdigest()==expected['sha256']:break
 else:
  url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+canonical+'/'+path
  req=urllib.request.Request(url,headers={'User-Agent':'math-fleet-static-verifier'})
  with urllib.request.urlopen(req,timeout=24) as response:b=response.read()
 assert hashlib.sha256(b).hexdigest()==expected['sha256'] and hash_blob(b)==expected['blob']
 target.write_bytes(b)
with concurrent.futures.ThreadPoolExecutor(4) as pool: list(pool.map(stage,baseline['inputs'].items()))
p=next((candidate/'proofs').glob('*.lean'));rel='proofs/'+p.name
(dest/'proofs').mkdir();shutil.copyfile(p,dest/rel)
cmd=[sys.executable,'-I','tools/lint.py',rel,'data/catalog.json']
r=subprocess.run(cmd,cwd=dest,text=True,capture_output=True)
v=json.loads(r.stdout)
ok=(r.returncode==0 and v.get('ok') is True and v.get('errors')==[] and v.get('file')==rel and v.get('theorem')=='OMA.solution' and v.get('target')=='OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2')
result={'kind':'upstream_static_lint_only','canonical':canonical,'canonical_inputs':baseline['inputs'],'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'argv':cmd,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'verdict':v,'passed':ok}
output.write_text(json.dumps(result,indent=2)+'\n');print(ok,v);sys.exit(0 if ok else 1)
