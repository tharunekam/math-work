"""Explore the next 278-cell density obstruction after the 138-cell lower theorem."""
from pathlib import Path
import itertools,json,subprocess,time,hashlib
D=Path(__file__).resolve().parent
N=278
rows=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,139) for a in range(N-2*d)]
rows += [[a+d*t+1 for t in range(17)] for d in range(1,18) for a in range(N-16*d)]
n=N
def add(*xs):
 v=[]
 for x in xs:
  if x is True:return
  if x is False:continue
  if -x in v:return
  if x not in v:v.append(x)
 rows.append(v)
def neg(x):
 return not x if type(x)==bool else -x
def count_grid(grid,cap):
 global n
 L=len(grid);M=[[True]+[False]*(cap+1)]
 for bit in grid:
  curr=[True]+list(range(n+1,n+cap+2));n+=cap+1
  prev=M[-1]
  for t in range(1,cap+2):
   # c(t) iff prev(t) or (bit and prev(t-1))
   add(neg(prev[t]),curr[t]);add(-bit,neg(prev[t-1]),curr[t])
   add(neg(curr[t]),prev[t],bit);add(neg(curr[t]),prev[t],prev[t-1])
  M.append(curr)
 add(neg(M[L][cap+1]),)
 for w,b in windows:
  for s in range(L-w+1):
   for v in range(cap+1):
    add(neg(M[s][v]),M[s+w][v+b] if v+b<=cap+1 else False)
 return M

import sys
mode=sys.argv[1]
windows={'pure':[],'known':[(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)],'with138':[(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8),(138,11)]}[mode]
A=count_grid(list(range(1,279,2)),11)
stem=D/('parity278-cap11-'+mode);f=stem.with_suffix('.cnf');f.write_text(f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
print(mode,len(rows),n,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical';t=time.monotonic()
try:
 with stem.with_suffix('.log').open('w') as out:r=subprocess.run([solver,'-c','450000','--lrat','--no-binary',str(f),str(stem.with_suffix('.lrat'))],stdout=out,stderr=subprocess.STDOUT,timeout=180)
 print('verdict',r.returncode,'elapsed',round(time.monotonic()-t,3),'bytes',stem.with_suffix('.lrat').stat().st_size,flush=True)
except subprocess.TimeoutExpired:print('time limit',flush=True)
