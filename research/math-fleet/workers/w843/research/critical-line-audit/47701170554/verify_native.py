"""Audit the complete original 38-module provider replay and isolate the failed density join."""
from hashlib import sha1,sha256
from pathlib import Path
import json,sys
from zipfile import ZipFile
p=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
digest=lambda b:sha256(b).hexdigest()
assert digest(p.read_bytes())=='a3cff4c6632d5ff90a16eec14004e36b27d493aa3a8f1089986b932621e3bdcd'
with ZipFile(p) as z:
 assert z.testzip() is None
 result=json.loads(z.read('kernel.json'));members=result['modules'];objects={}
 assert result['worker']=='7e31e65c14facd4dc346094032d8d95d2fa414c6' and 'x86_64-unknown-linux-gnu' in result['lean']
 assert result['exit']==1 and len(members)==50 and len({m['name'] for m in members})==50
 assert result['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
 assert result['provider']=='b6152785cc500eb1cb893d6799883d1f5aaff41b'
 assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in result['lean']
 for m in members:
  n=m['name']
  if n=='ClassicalGap':
   assert m['blocked_by']==['DensityTail']; continue
  b=z.read(n+'.log')
  assert digest(b)==m['stdout_sha256'],n
  if n=='DensityTail':
   assert m['exit']==1 and b.count(b'error(lean.unknownIdentifier)')==2 and 'Unknown identifier `É.ᾙ`' in b.decode() and 'Unknown identifier `ᾙ`' in b.decode()
  else:
   assert m['exit']==0 and len(m['object_sha256'])==64
   objects[n]={'sha256':m['object_sha256'],'source_sha256':m['source_sha256'],'seconds':m['seconds'],'warnings':m['warnings']}
  source=n.replace('.','/')+'.lean'
  file=('adapted-provider/' if n.startswith('Expdb.') else 'sources/')+source
  if file in z.namelist():assert digest(z.read(file))==m['source_sha256'],n
 for n,val in result['target_proof_sources'].items():
  b=z.read('adapted-provider/'+n.replace('.','/')+'.lean'); assert digest(b)==val['target_sha256'] and sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==val['target_blob']
 assert sum(n.startswith('Expdb.') for n in objects)==38 and len(objects)==48
 assert len(result['axioms'])==22 and all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in result['axioms'].values())
 rec={'run':47701170554,'job':146245342318,'artifact':16020298586,'original_zip_sha256':digest(p.read_bytes()),'exit':1,'registered_type':result['registered_type'],'provider_commit':result['provider'],'mathlib_commit':result['mathlib'],'lean':result['lean'],'source_worker':result['worker'],'original_partial_objects':objects,'axioms':result['axioms'],'failed':'DensityTail','blocked':'ClassicalGap','status':'48/50 original modules compiled, including all 38 ExpDB sources. Two unresolved uses of the same omitted canonical dyadic estimate. Whole candidate requires successful replay.'}
 out.write_text(json.dumps(rec,ensure_ascii=False,indent=2)+'\n');print(len(objects),'checked objects;',len(rec['axioms']),'accepted output reports')
