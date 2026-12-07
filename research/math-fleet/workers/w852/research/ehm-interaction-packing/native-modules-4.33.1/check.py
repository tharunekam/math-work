from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
from datetime import datetime,timezone
base=Path(__file__).parent
lean=Path('/workspace/scratch/659b5f8257d7/lean-replay/lean-4.33.1-linux/bin/lean')
env=os.environ.copy()
env.pop('LD_LIBRARY_PATH', None)
env['LD_PRELOAD']='/dev/shm/w16-core-lib-4331/libleanshared.so'
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=':'.join([str(base),'/dev/shm/w383-full-init','/dev/shm/w852-mathlib-4331','/dev/shm/w16-lean-core-4331'])
def sha(data):return hashlib.sha256(data).hexdigest()
def filehash(path):
 with open(path,'rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
libhash=filehash(env['LD_PRELOAD'])
assert libhash==filehash(lean.parent.parent/'lib/lean/libleanshared.so')=='23d636cac1cadcba37beac30eff9b9b20d66cee726cf5defb4ae39f1284a3e5a'
version=subprocess.check_output([lean,'--version'],env=env,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
def check(n,seen):
 if n in seen:return
 seen.add(n);s=base/(n+'.lean');o=base/(n+'.olean');rec=base/(n+'.json')
 for imp in re.findall(r'^import ([\w.]+)',s.read_text(),re.M):
  if (base/(imp+'.lean')).is_file():check(imp,seen)
 if o.is_file() and rec.is_file():
  info=json.loads(rec.read_text())
  if info.get('accepted') and info.get('source_sha256')==filehash(s) and info.get('object_sha256')==filehash(o):return
 cmd=[str(lean),'-j1','-M5700','-DElab.async=false','-DwarningAsError=true','--json','-o',str(o),str(s)]
 started=datetime.now(timezone.utc).isoformat();r=subprocess.run(cmd,cwd=base,env=env,capture_output=True);end=datetime.now(timezone.utc).isoformat()
 (base/(n+'.stdout')).write_bytes(r.stdout);(base/(n+'.stderr')).write_bytes(r.stderr)
 reports=[json.loads(x) for x in r.stdout.decode().splitlines() if x.startswith('{')]
 audits={};bad=[x['data'][:950] for x in reports if x['severity']!='information']
 for x in reports:
  m=re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",x.get('data','').strip())
  if m:audits[m[1]]=[a.strip() for a in (m[2] or '').split(',') if a.strip()]
 want=set(re.findall(r'^#print axioms (\S+)',s.read_text(),re.M))
 ok=r.returncode==0 and not bad and not r.stderr and o.is_file() and set(audits)==want and all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in audits.values())
 info=dict(module=n,accepted=ok,source_sha256=filehash(s),version=version,compiler_sha256=filehash(lean),official_library_sha256=libhash,command=cmd,LEAN_PATH=env['LEAN_PATH'],LD_PRELOAD=env['LD_PRELOAD'],started_utc=started,finished_utc=end,exit_status=r.returncode,audits=audits,stdout_sha256=sha(r.stdout),stderr_sha256=sha(r.stderr),object_sha256=filehash(o) if ok else None)
 rec.write_text(json.dumps(info,indent=2)+'\n')
 print(n,ok,r.returncode,len(audits),bad[:4],r.stderr.decode()[:180],flush=True)
 if not ok:raise SystemExit(1)
seen=set()
for module in sys.argv[1:]:check(module,seen)

