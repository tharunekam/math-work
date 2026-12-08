"""Apply the official planner locally along a five-commit, single-target history.

This builds Git objects only. Publication uses a separate fast-forward of the final
commit after rechecking the two live branch heads and the PR head.
"""
from datetime import UTC, datetime
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import importlib.util
import json
import os
import subprocess

parser=argparse.ArgumentParser()
parser.add_argument('--repo',type=Path,required=True)
parser.add_argument('--modern',required=True)
parser.add_argument('--legacy',required=True)
parser.add_argument('--receipt-commit',required=True)
parser.add_argument('--receipt-path',required=True)
parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args()
repo=args.repo.resolve()
env={**os.environ,'GIT_AUTHOR_NAME':'MO 489584 reconciliation','GIT_AUTHOR_EMAIL':'87104995+tharunekam@users.noreply.github.com','GIT_COMMITTER_NAME':'MO 489584 reconciliation','GIT_COMMITTER_EMAIL':'87104995+tharunekam@users.noreply.github.com'}
def git(*argv,data=None,index=None):
  return subprocess.check_output(['git','-C',str(repo),*map(str,argv)],input=data,env={**env,**({'GIT_INDEX_FILE':str(index)} if index else {})})
def rev(name):
  return git('rev-parse',name).decode().strip()
modern_path='research/agent-operations/CONTROL.json'
legacy_path='research/math-fleet/CONTROL.json'
pinned_planner='bd880de4237f5fb4c5bcabd40358eeb6a18584aa'
target='mo-489584'
key='lefttosolve:'+target
run_id='mo489584-pr193210-checked-head-dec08'
new_digest='b3380218fb624542212e692e5684cb18d4fc9376a0980370235f854356a88867'
old_digest='7e87f9ba618b39fbf9ae7ffb985af7da00c2fa92d1e9696ca4c7fce6d675a5c1'
pr='https://github.com/lefttosolve2/open-math-agents/pull/193210'
head=rev(args.modern)
legacy=rev(args.legacy)
source=git('show',head+':'+modern_path)
original=json.loads(source)['tasks']
record=original[key]
if record['phase']!='submitted' or record['submission']!=pr:
  raise SystemExit('Submission changed; fresh reconciliation required.')
if record.get('proof_sha256')==new_digest:
  args.out.write_text(json.dumps({'initial':head,'legacy':legacy,'final_head':head,'final':record,'steps':[]},indent=2)+'\n')
  print('Digest already reconciled.')
  raise SystemExit(0)
assert record['proof_sha256']==old_digest
initial_generation=record['generation']
initial=head
legacy_blob=rev(legacy+':'+legacy_path)
legacy_raw=git('show',legacy+':'+legacy_path)
checkpoint={'commit':rev(args.receipt_commit),'path':args.receipt_path}
evidence=json.loads(git('show',checkpoint['commit']+':'+checkpoint['path']))
assert evidence['problem']==target and evidence['new_head']=='bd332363295700b0587aa050c96aaf824f571b6c' and evidence['candidate_sha256']==new_digest and evidence['verdict']['verdict']=='accepted'
steps=[]
with TemporaryDirectory() as tmp:
  tmp=Path(tmp); plannerfile=tmp/'planner.py'
  assert rev(pinned_planner+':tools/agent_claims.py')=='542477b7681c3b2c082689038e4fd6d59bc5a66b'
  plannerfile.write_bytes(git('show',pinned_planner+':tools/agent_claims.py'))
  spec=importlib.util.spec_from_file_location('official_planner',plannerfile)
  planner=importlib.util.module_from_spec(spec);spec.loader.exec_module(planner)
  if planner.live(record['expires_at'],datetime.now(UTC)):
    raise SystemExit('An active owner has the task.')
  for op in ('claim','rework','ready','claim','submit'):
    data=json.loads(source); old=data['tasks'][key]
    action={'op':op,'task':target,'track':'lefttosolve','run_id':run_id,'now':datetime.now(UTC).isoformat()}
    if op!='claim':action.update(generation=old['generation'],checkpoint=checkpoint)
    if op=='rework':action['reason']='Reconcile the previously accepted proof digest to the independently checked replacement on the same upstream pull request.'
    if op=='ready':action['proof_sha256']=new_digest
    if op=='submit':action['url']=pr
    plan=planner.plan(source,action,head,rev(head+':'+modern_path),legacy_raw=legacy_raw,legacy_head=legacy,legacy_blob=legacy_blob)
    assert plan['changed'] and plan['status']==op and plan['expected_head']==head and plan['legacy_head']==legacy
    new=plan['content'].encode()
    after=json.loads(new)
    assert after['revision']==data['revision']+1
    assert {k for k in after['tasks']|data['tasks'] if after['tasks'].get(k)!=data['tasks'].get(k)}=={key}
    blob=git('hash-object','-w','--stdin',data=new).decode().strip()
    assert blob==plan['new_blob']
    index=tmp/'index'
    git('read-tree',head,index=index)
    git('update-index','--add','--cacheinfo','100644,'+blob+','+modern_path,index=index)
    tree=git('write-tree',index=index).decode().strip()
    head=git('commit-tree',tree,'-p',head,'-m',f'MO 489584: {op} the verified replacement on existing PR 193210').decode().strip()
    source=new
    steps.append({'op':op,'commit':head,'generation':plan['generation'],'phase':plan['phase']})
final=json.loads(source)['tasks'][key]
assert final['phase']=='submitted' and final['submission']==pr and final['proof_sha256']==new_digest and final['checkpoint']==checkpoint and final['expires_at'] is None and final['generation']==initial_generation+2
assert git('diff','--name-only',initial,head).decode().splitlines()==[modern_path]
result={'initial':initial,'legacy':legacy,'final_head':head,'checkpoint':checkpoint,'final':final,'steps':steps}
args.out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'initial':initial,'final':head,'generation':final['generation'],'verified':True}))
