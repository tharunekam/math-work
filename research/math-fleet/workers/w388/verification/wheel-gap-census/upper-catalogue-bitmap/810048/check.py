"""Check each source in a separate stock process and read back the exact object and audit."""
from pathlib import Path
import hashlib,json,sys,os,subprocess,time,re,resource
D=Path(__file__).resolve().parent
m=json.loads((D/'order.json').read_bytes())
lean=Path(sys.argv[1]).resolve()
env=dict(os.environ,LEAN_PATH=str(D)+':'+os.environ['LEAN_PATH'],LEAN_NUM_THREADS='1')
ver=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.33.1' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'in ver
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for name in m['modules']:
 s=D/(name+'.lean');o=s.with_suffix('.olean');receipt=s.with_suffix('.receipt.json');log=s.with_suffix('.log')
 assert sha(s)==m['hashes'][name]
 if receipt.exists():
  j=json.loads(receipt.read_bytes())
  if j['accepted'] and j['source_sha256']==sha(s) and j['object_sha256']==sha(o) and j['stdout_sha256']==sha(log):continue
 cmd=[str(lean),'-j1','-M'+('1250'if name in ['Cover810047','OldInterval']else '260'),'-DElab.async=false','-DwarningAsError=true','--json','--root='+str(D),'-o',str(o),str(s)]
 before=time.monotonic();res=subprocess.run(cmd,env=env,cwd=D,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=580)
 log.write_bytes(res.stdout);data=[json.loads(l) for l in res.stdout.splitlines() if l];exp=0 if name=='ExtensionConstants'else (2 if name=='Cover810047'else 1)
 audits=[v['data']for v in data if 'axioms'in v['data']];accepted=res.returncode==0 and o.exists() and all(v['severity']=='information'for v in data) and len(audits)==exp
 for v in audits:
  for term in re.findall(r'\[([^\]]*)\]',v):accepted &= set(term.split(', ')) <= {'propext','Quot.sound','Classical.choice'}
 j=dict(module=name,child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,accepted=accepted,exit=res.returncode,argv=cmd,source_sha256=sha(s),object_sha256=sha(o)if o.exists()else None,stdout_sha256=sha(log),audits=audits,version=ver,env={k:env.get(k)for k in ['LEAN_PATH','LD_PRELOAD','LEAN_NUM_THREADS']},elapsed_seconds=round(time.monotonic()-before,3))
 receipt.write_text(json.dumps(j,indent=2)+'\n');print(name,res.returncode,accepted,j['elapsed_seconds'],flush=True)
 if not accepted:
  print(res.stdout.decode()[:1600],flush=True);raise SystemExit(1)
