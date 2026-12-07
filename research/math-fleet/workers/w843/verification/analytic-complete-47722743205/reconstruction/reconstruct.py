"""Recreate all analytic source bytes used in the original accepted native kernel run."""
from pathlib import Path
from hashlib import sha1,sha256
from zipfile import ZipFile
import subprocess,json,sys
p=Path(__file__).resolve().parent;root=p.parents[1];worker=root/'worker.git';repo=p/'provider.git'
sha='e2131d0676bf7e44e1bb9e6fedb1e9c834cc2c7e';wp='research/math-fleet/workers/w843/research/'
def git(repo,*args,data=None):return subprocess.check_output(['git','-C',str(repo),*args],input=data)
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
manifest_raw=git(worker,'show',sha+':'+wp+'exponent-pairs/graph.json')
adapters_raw=git(worker,'show',sha+':'+wp+'critical-line/provider-adapters.json')
manifest=json.loads(manifest_raw);adapt=json.loads(adapters_raw)
assert manifest['provider_sha']=='b6152785cc500eb1cb893d6799883d1f5aaff41b'
(p/'graph.json').write_bytes(manifest_raw);(p/'provider-adapters.json').write_bytes(adapters_raw)
if not repo.exists():
 subprocess.run(['git','init','--bare','--quiet',str(repo)],check=True)
 git(repo,'remote','add','origin','https://github.com/teorth/expdb.git')
 git(repo,'config','remote.origin.promisor','true')
 git(repo,'config','remote.origin.partialclonefilter','blob:none')
git(repo,'fetch','--quiet','--no-tags','--no-auto-maintenance','--depth=1','--filter=blob:none','origin',manifest['provider_sha'])
ids=[e['blob']for e in manifest['order']]
git(repo,'fetch','--quiet','--no-tags','--no-auto-maintenance','--filter=tree:0','--stdin','origin',data=('\n'.join(ids)+'\n').encode())
out=p/'sources';out.mkdir(exist_ok=True);rows={}
with ZipFile(p.parent/'native-complete-47722743205/original.zip')as z:
 kernel=json.loads(z.read('kernel.json'));expected={m['name']:m for m in kernel['modules']}
 for e in manifest['order']:
  name=e['module'];raw=git(repo,'cat-file','blob',e['blob'])
  assert blob(raw)==e['blob'] and sha256(raw).hexdigest()==e['sha256']
  if name in adapt:
   spec=adapt[name];assert spec['original_blob']==e['blob'] and spec['original_sha256']==e['sha256']
   for edit in spec['edits']:
    old,new=edit['old'].encode(),edit['new'].encode();assert raw.count(old)==edit['count'];raw=raw.replace(old,new)
   assert sha256(raw).hexdigest()==spec['adapted_sha256']
  assert sha256(raw).hexdigest()==expected[name]['source_sha256']
  dest=out/e['path'];dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
  rows[name]={'path':e['path'],'sha256':sha256(raw).hexdigest(),'bytes':len(raw),'provider_blob':e['blob'],'target_blob':blob(raw)}
 for name,m in expected.items():
  if name in rows:continue
  rel=name.replace('.','/')+'.lean';raw=z.read('sources/'+rel)
  assert sha256(raw).hexdigest()==m['source_sha256'];dest=out/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
  rows[name]={'path':rel,'sha256':sha256(raw).hexdigest(),'bytes':len(raw),'target_blob':blob(raw)}
 assert len(rows)==50
 summary={'original_artifact':16023962440,'original_sha256':sha256((p.parent/'native-complete-47722743205/original.zip').read_bytes()).hexdigest(),'kernel_worker':sha,'provider':manifest['provider_sha'],'modules':rows,'total_bytes':sum(m['bytes']for m in rows.values())}
 (p/'source-identities.json').write_text(json.dumps(summary,indent=2)+'\n')
 print('RECONSTRUCTED',len(rows),summary['total_bytes'],flush=True)
