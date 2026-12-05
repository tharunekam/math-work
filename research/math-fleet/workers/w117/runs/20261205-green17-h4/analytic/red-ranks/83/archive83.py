"""Check positive-hint refutations and independently verify all original-row lower witnesses."""
from pathlib import Path
import sys,hashlib,json,itertools,subprocess
import tarfile
d=Path(__file__).resolve().parent
trim=Path('/workspace/scratch/3a5d334baf73/green17-analytic/kernel-results/lower204/trim_replay.py')
from importlib.util import spec_from_file_location,module_from_spec
spec=spec_from_file_location('rt',trim);new=module_from_spec(spec);spec.loader.exec_module(new)
indexes=[(0,0,154),(0,1,135),(0,2,182),(0,3,230),(0,4,85),(0,5,85),(0,6,85),(0,7,85),(1,0,119),(1,1,136),(1,2,179),(1,3,195)]
patterns=[[15,32,37,51,66],[15,32,37,53,66],[15,32,43,53,66],[15,32,43,57,66],[16,25,39,50,67],[16,29,39,50,67],[16,29,45,50,67],[16,31,45,50,67]]
def archive83():
 items=[];files=[]
 for offs,j,n in indexes:
  p='edge83-' if offs==0 else 'edge83-offset1-'
  high=d/(p+f'{n}-{j}-1');low=d/(p+f'{n-1}-{j}-1')
  cnf=high.with_suffix('.cnf');raw=high.with_suffix('.lrat');proof=high.with_suffix('.trim.lrat')
  base=int(cnf.open().readline().split()[3])
  tr=new.trim(raw,proof,base);rr=new.replay(cnf,proof)
  strict=json.loads(subprocess.check_output([str(d/'strict-positive'),str(cnf),str(proof)]))
  assert tr['retained_steps']==strict['retained_steps']==rr['verified_steps']
  val=[int(t) for line in low.with_suffix('.log').read_text().splitlines() if line.startswith('v ') for t in line.split()[1:]]
  reds={v-1 for v in val if v>0};assert set(range(1,n))=={abs(v) for v in val if v}
  assert sorted(i-offs for i in reds if offs<=i<offs+83)==patterns[j]
  assert not any(a in reds and a+k in reds and a+2*k in reds for k in range(1,(n-2)//2+1) for a in range(n-1-2*k))
  assert all(any(a+i*k in reds for i in range(17)) for k in range(1,(n-2)//16+1) for a in range(n-1-16*k))
  entry=dict(offset=offs,index=j,pattern=patterns[j],first_forbidden=n,predecessor_reds=sorted(reds),cnf_sha256=new.digest(cnf),retained_positive_lrat=new.digest(proof),checked=strict)
  files+=[cnf,proof];items.append(entry)
 meta=d/'edge83-dualprimal.json';meta.write_text(json.dumps(items,indent=2)+'\n')
 files+=[meta]
 with tarfile.open(d/'edge83-dualprimal.tar.xz','w:xz',preset=3) as tar:
  for f in files:tar.add(f,arcname=f.name)
 print('positive steps, hints:',sum(i['checked']['retained_steps'] for i in items),sum(i['checked']['retained_hints'] for i in items))
 print(new.digest(d/'edge83-dualprimal.tar.xz'))
archive83()
