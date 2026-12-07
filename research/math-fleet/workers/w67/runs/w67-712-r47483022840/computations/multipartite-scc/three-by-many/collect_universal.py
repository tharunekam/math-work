"""Check disjoint exhaustive partitions and store their full process outputs."""
from pathlib import Path
from hashlib import sha1,sha256
import json,sys
p=Path(__file__).resolve().parent;K=int(sys.argv[1]);parts=p/f'universal-{K}-parts'
def blob(f):
 b=f.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
source=blob(p/'universal.cpp');runs=[];agg=[0]*6;depth=0
for l in range(8):
 for r in range(0,64,4):
  f=parts/f'{l}-{r:02d}.json';v=json.loads(f.read_bytes());cmd=v['command']
  assert list(map(int,cmd[1:]))==[K,16,l,r,r+4] and v['source']==source and not v['stderr'] and v['exit_status']==0
  code,k,n,nodes,bern,short,splits,polars,h=map(int,v['stdout'].split())
  assert (code,k,n)==(126,K,2880) and n+2*splits==nodes==bern+short+splits and h<=16
  agg=[a+b for a,b in zip(agg,[n,nodes,bern,short,splits,polars],strict=True)];depth=max(depth,h);runs.append(v)
assert len(runs)==128 and agg[0]==8*64*720
fields=['root_products','visited_products','bernstein_leaves','short_mass_leaves','bisections','polar_evaluations']
out=p/f'receipt-universal-{K}.json';out.write_text(json.dumps(dict(source_git_blob=source,compiled_binary_sha256=sha256((p/'universal').read_bytes()).hexdigest(),aggregate={**dict(zip(fields,agg,strict=True)),'maximum_depth':depth},commands_and_outputs=runs),indent=2)+'\n');print(blob(out),dict(zip(fields,agg)),depth)
