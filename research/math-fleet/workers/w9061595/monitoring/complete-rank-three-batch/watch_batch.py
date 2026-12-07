"""Track the four certified files of PR 222340 and archive their canonical disposition."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

data=Path(sys.argv[1]).resolve()
data.mkdir(exist_ok=True,parents=True)
manifest=json.loads((data/'manifest.json').read_text())
source='https://github.com/lefttosolve2/open-math-agents.git'
research='https://github.com/tharunekam/math-work.git'
worker='research/math-fleet/w9061595'
task='research/lefttosolve/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H2'
folder=Path('research/math-fleet/workers/w9061595')
canonical=data/'upstream.git'

def utc():return datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()
def run(args,cwd=None,stdin=None):
 result=subprocess.run(args,cwd=cwd,input=stdin,capture_output=True,timeout=170)
 if result.returncode:raise RuntimeError(result.stderr.decode(errors='replace')[-750:])
 return result.stdout
def put(path,value):
 temp=path.with_suffix('.new')
 temp.write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n');temp.replace(path)
def archive(snapshot,disposition):
 with tempfile.TemporaryDirectory(dir=data) as name:
  w=Path(name)
  run(['git','clone','-q','--depth=1','--filter=blob:none','--no-checkout','--single-branch','--branch',worker,research,'.'],w)
  wanted=[folder/'STATE.json',folder/'CLAIM.json',folder/'monitoring/canonical/pr-222340-batch.json']
  run(['git','sparse-checkout','set','--no-cone','--stdin'],w,('\n'.join('/'+str(p) for p in wanted)+'\n').encode())
  run(['git','checkout','-q',worker],w)
  previous=run(['git','rev-parse','HEAD'],w).decode().strip()
  alias=run(['git','ls-remote','origin','refs/heads/'+task],w).decode().split()[0]
  if previous!=alias:raise RuntimeError('worker and task have different tips; retry after reconciliation')
  end=w/wanted[2];end.parent.mkdir(parents=True,exist_ok=True)
  put(end,dict(snapshot,disposition=disposition))
  st=w/wanted[0];state=json.loads(st.read_text())
  if disposition=='MERGED':
   state.update(status='MERGED',reduction_status='MERGED',first_child_status='MERGED',second_child_status='MERGED',third_child_status='MERGED')
   cl=w/wanted[1];claim=json.loads(cl.read_text());claim.update(status='MERGED',merged_at=snapshot['pr'].get('merged_at'),canonical_commit=snapshot['main']);put(cl,claim)
  state.update(canonical_disposition=disposition,canonical_files_verified=True,canonical_commit=snapshot['main'],updated_at=snapshot['checked']);put(st,state)
  run(['git','add','--sparse',*map(str,wanted)],w)
  run(['git','-c','user.name=tharunekam','-c','user.email=tharunekam@users.noreply.github.com','commit','-qm','Record the exact four-file canonical disposition of Erdős 19 PR 222340'],w)
  run(['git','push','-q','--atomic','--force-with-lease=refs/heads/'+worker+':'+previous,'--force-with-lease=refs/heads/'+task+':'+previous,'origin','HEAD:refs/heads/'+worker,'HEAD:refs/heads/'+task],w)
  return run(['git','rev-parse','HEAD'],w).decode().strip()
if not canonical.exists():run(['git','init','-q','--bare',str(canonical)])
git=['git','--git-dir='+str(canonical)]
run(git+['config','remote.upstream.url',source]);run(git+['config','remote.upstream.promisor','true'])
while True:
 try:
  query='{state,merged,merged_at,merge_commit_sha,mergeable_state,head:.head.sha,url:.html_url}'
  pr=json.loads(run(['gh','api','repos/lefttosolve2/open-math-agents/pulls/222340','--jq',query]))
  main=run(['git','ls-remote',source,'refs/heads/main']).decode().split()[0]
  prev=(data/'main.sha').read_text().strip() if (data/'main.sha').exists() else ''
  if main!=prev:
   run(git+['fetch','-q','--depth=1','--filter=blob:none','--no-tags','upstream',main])
   (data/'main.sha').write_text(main+'\n')
  rows=run(git+['ls-tree',main,'--',*[f['path'] for f in manifest['files']]]).decode().splitlines()
  actual={r.split('\t',1)[1]:r.split('\t',1)[0].split()[-1] for r in rows}
  present={}
  for f in manifest['files']:
   if actual.get(f['path'])==f['git_blob']:
    buf=run(git+['cat-file','blob',f['git_blob']])
    if len(buf)==f['bytes'] and hashlib.sha256(buf).hexdigest()==f['sha256']:present[f['path']]=f['sha256']
  obs=dict(checked=utc(),main=main,pr=pr,verified_files=present,expected_files=manifest['files'])
  put(data/'latest.json',obs)
  if len(present)==len(manifest['files']):
   mark='MERGED' if pr['merged'] else 'ALL_FILES_LANDED_ON_MAIN'
   rec=data/(mark+'.json')
   if not rec.exists():put(rec,dict(research_commit=archive(obs,mark),canonical=main,checked=utc()))
   if pr['merged']:break
 except (OSError,ValueError,IndexError,RuntimeError,subprocess.TimeoutExpired) as e:
  (data/'retry.log').write_text(utc()+' '+str(e)[-800:]+'\n')
 time.sleep(300)
