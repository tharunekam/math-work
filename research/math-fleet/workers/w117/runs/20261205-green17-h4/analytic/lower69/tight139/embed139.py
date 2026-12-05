"""Test whether either exhaustive eleven-red 139-cell parity half extends to an original 278-cell coloring, without bounding the other parity."""
from pathlib import Path
import subprocess,hashlib,time
D=Path(__file__).resolve().parent;sets=[set(map(int,l.split())) for l in (D/'all139-basic-candidates.txt').read_text().splitlines()]
assert len(sets)==2 and sets[0]=={138-i for i in sets[1]}
N=278;rows=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,139) for a in range(N-2*d)]+[[a+i*d+1 for i in range(17)] for d in range(1,18) for a in range(N-16*d)]
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
for m,S in enumerate(sets):
 for p in [0,1]:
  allrows=rows+[[(2*j+p+1)*(1 if j in S else -1)] for j in range(139)];stem=D/f'embed139-{m}-{p}';cnf=stem.with_suffix('.cnf');trace=stem.with_suffix('.lrat')
  cnf.write_text(f'p cnf 278 {len(allrows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in allrows))
  t=time.monotonic()
  with stem.with_suffix('.log').open('w') as f:r=subprocess.run([solver,'-c','200000','--lrat','--no-binary',str(cnf),str(trace)],stdout=f,timeout=100)
  print(m,p,r.returncode,round(time.monotonic()-t,3),trace.stat().st_size,hashlib.sha256(cnf.read_bytes()).hexdigest(),flush=True)
