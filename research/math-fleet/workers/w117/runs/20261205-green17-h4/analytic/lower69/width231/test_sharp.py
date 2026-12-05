"""Find the shortest adjacent interval excluding an extremal four-red parity shape; retain primal witnesses and dual refutations at its boundary."""
from pathlib import Path
import json,subprocess,time,hashlib,sys
d=Path(__file__).resolve().parent
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
def run(n,t,s):
 rows=[[-(a+1),-(a+k+1),-(a+2*k+1)] for k in range(1,(n-1)//2+1) for a in range(n-2*k)]
 rows += [[a+i*k+1 for i in range(17)] for k in range(1,(n-1)//16+1) for a in range(n-16*k)]
 rows += [[(s+2*j+1)*(1 if j in (t,t+17,t+22,t+39) else -1)] for j in range(69)]
 stem=f'global69-{n}-{t}-{s}'
 cnf=d/(stem+'.cnf');trace=d/(stem+'.lrat');log=d/(stem+'.log')
 cnf.write_text(f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in rows))
 with log.open('w') as o:
  v=subprocess.run([solver,'--lrat','--no-binary',str(cnf),str(trace)],stdout=o,stderr=subprocess.STDOUT,timeout=75)
 result=v.returncode
 print(n,t,result,trace.stat().st_size,flush=True)
 assert result in (10,20)
 return result

for t,s in [(15,3),(16,1)]:run(230,t,s)
