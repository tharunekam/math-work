"""Persist the exact accepted native archive on its owning worker branch with fast-forward race checks."""
from pathlib import Path
from hashlib import sha256
from urllib.request import Request,urlopen
from zipfile import ZipFile
from datetime import datetime,timezone
import json,subprocess,shutil,os
root=Path.cwd();repo=root/'work';branch='research/math-fleet/w843'
target='research/math-fleet/workers/w843/verification/analytic-complete-47722743205'
packet=Path(os.environ['RUNNER_TEMP'])/'w843-analytic-original.zip'
expected='a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee'
with urlopen(Request('https://nightly.link/tharunekam/math-work/actions/artifacts/16023962440.zip',headers={'User-Agent':'W843 accepted original receipt archive'}),timeout=90)as response:
 with packet.open('wb')as f:
  while data:=response.read(1<<20):f.write(data)
assert packet.stat().st_size==30661395 and sha256(packet.read_bytes()).hexdigest()==expected
with ZipFile(packet)as z:
 assert z.testzip() is None
 k=json.loads(z.read('kernel.json'));assert k['exit']==0 and len(k['modules'])==50 and k['worker']=='e2131d0676bf7e44e1bb9e6fedb1e9c834cc2c7e'
 for m in k['modules']:
  assert m['exit']==0
  assert sha256(z.read('objects/'+m['name'].replace('.','/')+'.olean')).hexdigest()==m['object_sha256']
  assert sha256(z.read(m['name']+'.log')).hexdigest()==m['stdout_sha256']
 assert {'Fleet687.ClassicalGap.registered_gap','Fleet687.ClassicalGap.registered_mass'}<=k['axioms'].keys()
 assert all(set(a)<={'propext','Classical.choice','Quot.sound'}for a in k['axioms'].values())
def git(*args,check=True):
 r=subprocess.run(['git','-C',str(repo),*args],capture_output=True,text=True,check=check)
 if check:return r.stdout.strip()
 return r
git('config','user.name','Math Fleet');git('config','user.email','math-fleet@users.noreply.github.com')
out=root/'result';out.mkdir(exist_ok=True)
for attempt in range(6):
 git('fetch','--quiet','--no-tags','--depth=1','origin','refs/heads/'+branch)
 head=git('rev-parse','FETCH_HEAD');git('checkout','--quiet','--detach',head)
 dest=repo/target;dest.mkdir(parents=True,exist_ok=True)
 baseline=dest/'verified.json'
 assert baseline.is_file()
 proof=json.loads(baseline.read_bytes())
 assert proof['status']=='KERNEL_ACCEPTED_50_MODULES' and proof['original']['sha256']==expected and proof['run']==47722743205
 already=dest/'original.zip'
 if already.is_file():
  assert sha256(already.read_bytes()).hexdigest()==expected
  record={'commit':head,'already_present':True,'archive_sha256':expected};break
 shutil.copyfile(packet,already)
 record={'artifact':16023962440,'run':47722743205,'job':146313932460,'bytes':packet.stat().st_size,'sha256':expected,'verified_objects':len(k['modules']),'collector_worker':os.environ['GITHUB_SHA'],'original_worker':k['worker'],'captured':datetime.now(timezone.utc).isoformat()}
 (dest/'archive-provenance.json').write_text(json.dumps(record,indent=2)+'\n')
 git('add','--sparse','--',target+'/original.zip',target+'/archive-provenance.json')
 assert sorted(git('diff','--cached','--name-only').splitlines())==sorted([target+'/original.zip',target+'/archive-provenance.json'])
 git('commit','--quiet','-m','Erdos687: preserve the complete original 50-module accepted native archive and every compiled object')
 new=git('rev-parse','HEAD')
 pushed=git('push','--porcelain','origin','HEAD:refs/heads/'+branch,check=False)
 if pushed.returncode==0:
  remote=git('ls-remote','origin','refs/heads/'+branch).split()[0]
  if remote!=new:
   git('fetch','--quiet','--depth=1','origin','refs/heads/'+branch)
   assert git('rev-parse','FETCH_HEAD:'+target+'/original.zip')=='11b0d6387f86ac399a78f42579a537ee0c102232'
  record.update(commit=new,readback_head=remote)
  break
 if not any(word in pushed.stderr.lower()for word in ('fetch first','non-fast-forward','stale','rejected')):
  raise RuntimeError(pushed.stderr[:600])
else:raise RuntimeError('worker advanced repeatedly; verified archive remains at the pinned original artifact')
(out/'archive-verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
