"""Rerun each minimized cube in CaDiCaL, backward-trim its RUP proof, and measure hints."""
from pathlib import Path
import json,subprocess,sys,collections,io,time,zlib
from tempfile import TemporaryDirectory
d=Path(sys.argv[1]).resolve();q=d/'core-proofs';q.mkdir(exist_ok=True)
a=json.loads((d/'mincores-0.json').read_text())['clauses']
base=(d/'rows.cnf').read_text().split('\n',1)[1].encode()
roots=[frozenset(map(int,x.split()[2:]))for x in (d/'roots.txt').read_text().splitlines()]
tool=sys.argv[2] if len(sys.argv)>2 else 'cadical';rows=[]
for idx,cl in enumerate(a):
 size0=8779+len(cl);args=f'p cnf 1040 {size0}\n'.encode()+base+''.join(f'{n} 0\n'for n in cl).encode()
 with TemporaryDirectory(dir=q) as tm:
  out=Path(tm)/'proof.lrat';run=subprocess.run([tool,'--lrat','--no-binary','-q','-n','-',str(out)],input=args,capture_output=True)
  assert run.returncode==20
  lines={}
  for line in out.read_text().splitlines():
   x=line.split()
   if x[1]=='d':continue
   num=int(x[0]);end=x.index('0');cs=list(map(int,x[1:end]));hs=list(map(int,x[end+1:-1]));lines[num]=[cs,hs]
   if not cs:last=num
  used={last};req=set();count=0
  for k in reversed(lines):
   if k in used:
    count+=len(lines[k][1])
    for h in lines[k][1]:
     if h<0:raise Exception('RAT',idx)
     if h>size0:used.add(h)
     else:req.add(h)
  proof=[[k,*lines[k]]for k in sorted(used)];z=zlib.compress(json.dumps(proof,separators=(',',':')).encode(),6)
  (q/f'p{idx}.json.z').write_bytes(z)
  r={'case':idx,'cube':cl,'subset_pairs':sum(set(cl)<=t for t in roots),'steps':len(used),'hints':count,'inputs':len(req),'zlib':len(z)}
  rows.append(r)
  (d/'all-core-proofs.json').write_text(json.dumps(rows,indent=2)+'\n')
  if idx%30==0:print(idx,r['steps'],r['hints'],min(x['hints']for x in rows),flush=True)
