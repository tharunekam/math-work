import datetime
import hashlib
import json
import pathlib
import subprocess
import sys

repo=pathlib.Path('/workspace/scratch/5e79e4361529/fleet-math-work')
base=pathlib.Path(__file__).resolve().parent
run='codex-w03-5e79e4361529-20261203T1316Z-brave-publication'
planner=repo/'research/math-fleet/tools/coordination.py'
assert hashlib.sha256(planner.read_bytes()).hexdigest()=='d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0'
action=json.loads(pathlib.Path(sys.argv[1]).read_text())
out=pathlib.Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
subprocess.run(['git','-C',str(repo),'fetch','--no-tags','origin','math-fleet-control:refs/remotes/origin/math-fleet-control'],check=True,capture_output=True,timeout=25)
def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
head=git('rev-parse','origin/math-fleet-control').decode().strip()
tree=git('rev-parse',head+'^{tree}').decode().strip()
path='research/math-fleet/CONTROL.json'
blob=git('rev-parse',head+':'+path).decode().strip();raw=git('show',head+':'+path)
state=json.loads(raw);(out/'CONTROL.snapshot.json').write_bytes(raw)
action.update(worker='w03',run_id=run,now=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z'))
if action['op']!='acquire':
 lease=state['workers']['w03']['lease'];assert lease and lease['run_id']==run
 action['worker_generation']=lease['worker_generation']
 if lease['target'] is not None:
  tl=state['targets'][lease['target']]['lease'];assert tl['run_id']==run
  action.update(target=lease['target'],target_generation=tl['target_generation'])
(out/'action.json').write_text(json.dumps(action)+'\n')
for argv in [
 ['plan','--state',str(out/'CONTROL.snapshot.json'),'--action',str(out/'action.json'),'--blob-sha',blob,'--head-sha',head,'--output',str(out/'proposal.json')],
 ['verify-proposal','--state',str(out/'CONTROL.snapshot.json'),'--blob-sha',blob,'--head-sha',head,'--proposal',str(out/'proposal.json')]]:
 subprocess.run(['python3',str(planner),*argv],check=True,capture_output=True)
p=json.loads((out/'proposal.json').read_text());data=p['proposed_content'].encode();(out/'proposed-control.json').write_bytes(data)
metadata={'head':head,'tree':tree,'blob':blob,'new_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'result':p['result'],'confirmation':p.get('confirmation')}
(out/'metadata.json').write_text(json.dumps(metadata)+'\n');print(json.dumps(metadata))
