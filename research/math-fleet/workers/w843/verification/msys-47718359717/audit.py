"""Validate untouched GitHub Actions ZIP payload and derive per-member Lean receipts."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import re,json
here=Path(__file__).resolve().parent
archive=here/'original.zip'
digest=lambda b:sha256(b).hexdigest()
assert digest(archive.read_bytes())=='66b62490ff5c7536b3e976cb17cf658fc0be1036bd6b3320d5b962483afafc39'
with ZipFile(archive) as z:
 assert z.testzip() is None
 tree=json.loads(z.read('clean-tree.json'))
 assert (tree['base'],tree['commit'],tree['tree'])==('25cb41fcb31d56188156466ed68fedd82516328a','14706f89dd19cdd80a6e0b1c2683acc9444cb617','b5fcd8305f7f139aa9f1c7dbf33e0ab985902592')
 platform=json.loads(z.read('platform.json'));assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in platform['lean'] and platform['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
 expected={'Reduction':'6ccecd1c61a7917f93f97794e4f4a866e74cff6b','H1':'2b3d27ee11a84e0cf521d46402656a9ea2aa49ab','H2':'fe6f280cc93706aeca32f191f3651982c589a332','H3':'65ecd1b2e28e70f5b1ac74c9f7ce3c6fd5cb79f0','H4':'c038587dfb2023183f867fa3a70f167bbc5c7d5d'}
 result={}
 for name,blob in expected.items():
  read=lambda end:z.read(name+end)
  meta=tree['files'][name];v=json.loads(read('-verdict.json'));lint=json.loads(read('-lint.json'));rc=int(read('.exit'))
  assert meta['git_blob']==blob and lint['ok'] and not lint['errors'] and lint['file']==meta['path']==v['file']
  assert not read('-lint.stderr')
  assert (v['verdict'],rc)==(('accepted',0) if name in ('Reduction','H2','H3') else ('rejected',1))
  command=read('-command.txt').decode().strip()
  assert 'canonical/tools/check.sh '+meta['path']+' ' in command
  if rc==0:assert v['log'].rstrip().endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') and 'sorryAx' not in v['log']
  result[name]={'file':meta['path'],'blob':blob,'sha256':meta['sha256'],'bytes':meta['bytes'],'verdict':v['verdict'],'reason':v['reason'],'exit':rc,'command':command,'verdict_sha256':digest(read('-verdict.json')),'wall_times':read('-checker.log').decode().strip(),'warnings_in_checker_log':v['log'].count('warning:')}
 graph=json.loads(z.read('EndpointCycles.json'));assert graph['exit']==0 and graph['object_sha256']==digest(z.read('EndpointCycles.olean')) and not z.read('EndpointCycles.stderr') and all(a==['propext','Classical.choice','Quot.sound'] for a in graph['axioms'].values())
 data={'run':47718359717,'job':146299895833,'worker':'54640755ce8940483db205aaff424070b25b49c1','workflow':'.github/workflows/w843-fresh-five-windows.yml','original_archive':{'id':16023530386,'bytes':archive.stat().st_size,'sha256':digest(archive.read_bytes())},'clean_base':tree['base'],'clean_commit':tree['commit'],'clean_tree':tree['tree'],'platform':platform,'checker':'6098833f653126b3398d5827a352e3c171291b22','members':result,'strict_graph':graph}
 (here/'verified.json').write_text(json.dumps(data,indent=2)+'\n')
 print([(k,v['verdict'],v['warnings_in_checker_log'])for k,v in result.items()])
