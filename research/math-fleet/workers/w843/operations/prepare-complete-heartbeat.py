from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from urllib.request import Request,urlopen
import json,hashlib,subprocess,sys
d=Path(__file__).resolve().parent
mh,lh,ph,cp,now=sys.argv[1:]
prior=json.loads((d/'proposal-summary.json').read_bytes())
refs=dict(prior['refs'],mh=mh,lh=lh,ph=ph,cp=cp,cpPath='research/math-fleet/workers/w843/verification/analytic-complete-47722743205/verified.json',time=now)
items=[('registry.json',mh,'research/agent-operations/CONTROL.json'),('legacy.json',lh,'research/math-fleet/CONTROL.json'),('agent_claims.py',ph,'tools/agent_claims.py'),('checkpoint.json',refs['cp'],refs['cpPath'])]
def gid(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(row):
 name,head,path=row
 key={'registry.json':'mh','legacy.json':'lh','agent_claims.py':'ph','checkpoint.json':'cp'}[name]
 if prior['refs'][key]==head and gid((d/name).read_bytes())==prior['blobs'][name]:
  return name,prior['blobs'][name]
 u=f'https://raw.githubusercontent.com/tharunekam/math-work/{head}/{path}'
 for candidate in [u, f'https://cdn.jsdelivr.net/gh/tharunekam/math-work@{head}/{path}']:
  try:
   with urlopen(Request(candidate,headers={'User-Agent':'W843 immutable official planner state'}),timeout=25) as res:b=res.read()
   break
  except Exception as error:
   last=error
 else:raise last
 (d/name).write_bytes(b);return name,gid(b)
blobs=dict(ThreadPoolExecutor(max_workers=3).map(read,items))
check=json.loads((d/'checkpoint.json').read_bytes())
assert check['run']==47722743205 and check['status']=='KERNEL_ACCEPTED_50_MODULES'
assert len(check['modules'])==50 and all(m['exit']==0 for m in check['modules'])
assert check['original']['sha256']=='a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee'
for name in ['Fleet687.ClassicalGap.registered_gap','Fleet687.ClassicalGap.registered_mass']:
 assert set(check['axiom_audits'][name])=={'propext','Classical.choice','Quot.sound'}

target=json.loads((d/'registry.json').read_bytes())['tasks']['lefttosolve:Erdos687.erdos_687.parts.iii']
assert target['generation']==5 and target['phase']=='work' and target['run_id']=='w843-erdos687-jacobsthal' and target['expires_at']>now
action={**prior['action'],'now':now,'checkpoint':{'commit':cp,'path':refs['cpPath']}}
(d/'action.json').write_text(json.dumps(action)+'\n')
cmd=['python3','-I','agent_claims.py','--state','registry.json','--legacy-state','legacy.json','--head',mh,'--blob',blobs['registry.json'],'--legacy-head',lh,'--legacy-blob',blobs['legacy.json'],'--action','action.json']
run=subprocess.run(cmd,cwd=d,capture_output=True,check=True);q=json.loads(run.stdout)
assert q['changed'] and q['generation']==5 and q['expected_head']==mh and q['expected_blob']==blobs['registry.json']
raw=q['content'].encode();assert gid(raw)==q['new_blob']
(d/'new.json').write_bytes(raw);summ={k:v for k,v in q.items() if k!='content'}
result={'refs':refs,'blobs':blobs,'action':action,'official_command':cmd,'original_proposal':summ}
(d/'proposal-summary.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
