"""Bind published unaltered original ordinal sources to exact signed historical Lean case modules."""
from pathlib import Path
import json,gzip,hashlib,subprocess,tempfile
here=Path(__file__).resolve().parent;dest=here/'formal-direct17';dest.mkdir(exist_ok=True)
rc=here.parent/'regional-first-four';original=next(p for p in here.parents if (p/'input/inputs/formula.cnf').exists())/'input/inputs/formula.cnf';H=lambda b:hashlib.sha256(b).hexdigest();git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest();spec=[]
for root,remote in [('/dev/shm/w117-f6-direct-first','ten-direct'),('/dev/shm/w117-f6-direct-next','seven-direct')]:
 packet=Path(root);meta=json.loads((packet/'verified.json').read_bytes())
 for case in meta['records']:
  i=case['id'];sub=packet/str(i);name=f'{i}.u16.gz';m=json.loads((sub/'manifest.json').read_bytes())[name];parts=m['parts'];b=b''.join((sub/x['file']).read_bytes()for x in parts);assert H(b)==m['sha256'];raw=gzip.decompress(b);assert H(raw)==case['raw_sha256']and len(raw)==2*case['words']
  with tempfile.NamedTemporaryFile(dir='/dev/shm')as f:
   f.write(raw);f.flush();stat=json.loads(subprocess.check_output(['node',str(rc/'check.cjs'),str(original),str(rc/'canonical-roster.json'),str(i),f.name],text=True))
  assert stat['nodes']==case['words']and stat['conflicts']==case['conflicts'];spec.append(dict(id=i,file=f'case{i}.u16',gzip_parts=[f'../{remote}/{i}/'+x['file']for x in parts],packed_sha256=H(b),sha256=H(raw),git=git(raw),bytes=len(raw),nodes=stat['nodes'],replay=stat));print('confirmed independently',i,stat['nodes'],flush=True)
spec.sort(key=lambda r:r['id']);assert len(spec)==17
(dest/'direct.json').write_text(json.dumps(spec,indent=2)+'\n')
p=(here/'complete-pair/kernel.py').read_text();p=p.replace('assert id in [1201,1202,1203,1204,1211,1218,1705]','assert 0 <= id < 2191');compile(p,'kernel.py','exec');(dest/'kernel.py').write_text(p)
w=(here/'complete-pair/joined-1211-1218-1705.yml').read_text().replace('canonical Green17 signed cases 1211, 1218 and 1705','seventeen more canonical Green17 signed excluded guards').replace('joined-1211-1218-1705.yml','seventeen-new-original-guards.yml').replace('[1211, 1218, 1705]',str([x['id']for x in spec])).replace('native-adaptive/complete-pair','native-adaptive/formal-direct17')
(dest/'workflow.yml').write_text(w)
