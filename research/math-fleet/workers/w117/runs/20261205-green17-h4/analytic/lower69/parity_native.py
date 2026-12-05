from pathlib import Path
import time,subprocess,json
D=Path(__file__).resolve().parent;n=139
R=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,70) for a in range(n-2*d)]
R += [[a+j*d+1 for j in range(17)] for d in range(1,9) for a in range(n-16*d)]
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
for s in (0,69):
 for t in range(13,17):
  rows=R+[[(s+i+1)*(1 if i in (t,t+17,t+22,t+39) else -1)] for i in range(69)]
  stem=D/f'grid139fixed-{s}_{t}';f=stem.with_suffix('.cnf');q=stem.with_suffix('.lrat')
  f.write_text(f'p cnf 139 {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
  with stem.with_suffix('.log').open('w') as out:p=subprocess.run([solver,'--lrat','--no-binary',str(f),str(q)],stdout=out,stderr=subprocess.STDOUT,timeout=20)
  print(s,t,p.returncode,q.stat().st_size,flush=True)
