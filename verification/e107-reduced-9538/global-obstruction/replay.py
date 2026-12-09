from pathlib import Path
from hashlib import sha256
import datetime,json,sys,subprocess,time,gzip,lzma
root=Path(__file__).resolve().parent
def digest(p):return sha256(p.read_bytes()).hexdigest()
for tag in sys.argv[1:]:
 run=json.loads((root/(tag+'.json')).read_text())
 assert run['exit']==20 and digest(root/(tag+'.cnf'))==run['cnf']['sha256'] and digest(root/(tag+'.lrat'))==run['lrat_sha256']
 start=time.monotonic()
 proc=subprocess.run(['./check',tag],cwd=root,capture_output=True,text=True)
 rec={'proof_sha256':run['lrat_sha256'],'cnf_sha256':run['cnf']['sha256'],'verifier_source_sha256':digest(root/'check.cpp'),'verifier_sha256':digest(root/'check'),'command':['./check',tag],'exit':proc.returncode,'seconds':round(time.monotonic()-start,3),'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'stderr':proc.stderr}
 if not proc.returncode:
  rec.update(json.loads(proc.stdout))
  for label in ('clauses','hints'):
   raw=(root/(tag+'.trim.'+label)).read_bytes()
   rec[label]={'packed_bytes':len(raw),'sha256':sha256(raw).hexdigest(),'gzip_bytes':len(gzip.compress(raw,compresslevel=6,mtime=0)), 'xz_bytes':len(lzma.compress(raw,preset=3))}
 (root/(tag+'.proof-check.json')).write_text(json.dumps(rec,indent=2)+'\n')
 print(tag,json.dumps(rec),flush=True)
