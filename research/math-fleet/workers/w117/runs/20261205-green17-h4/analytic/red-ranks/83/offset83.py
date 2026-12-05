"""Locate the exact lengths permitting each of the eight native five-red 83-cell boundary patterns."""
from pathlib import Path
import json,subprocess,time,hashlib,sys
d=Path(__file__).resolve().parent
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
offset=int(sys.argv[2])
patterns=[[15,32,37,51,66],[15,32,37,53,66],[15,32,43,53,66],[15,32,43,57,66],[16,25,39,50,67],[16,29,39,50,67],[16,29,45,50,67],[16,31,45,50,67]]
def run(n,j,spacing,keep=False):
 x=patterns[j];rows=[[-(a+1),-(a+k+1),-(a+2*k+1)] for k in range(1,(n-1)//2+1) for a in range(n-2*k)]
 rows += [[a+i*k+1 for i in range(17)] for k in range(1,(n-1)//16+1) for a in range(n-16*k)]
 rows += [[(1+offset+spacing*i)*(1 if i in x else -1)] for i in range(83)]
 stem=d/(f'edge83-offset{offset}-{n}-{j}-{spacing}' if keep else f'trial83-offset{offset}-{j}-{spacing}')
 f=stem.with_suffix('.cnf');proof=stem.with_suffix('.lrat');log=stem.with_suffix('.log')
 f.write_text(f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
 with open(log,'w') as o:
  p=subprocess.run([solver,'-c','150000','--lrat','--no-binary',str(f),str(proof)],stdout=o,stderr=subprocess.STDOUT)
 code=p.returncode;print('trial',spacing,n,j,code,flush=True)
 if code==10:
  vals=[int(t) for line in log.read_text().splitlines() if line.startswith('v ') for t in line.split()[1:]]
  positive={i for i in vals if i>0}
  assert all(any(v in positive if v>0 else -v not in positive for v in r) for r in rows)
 return code
s=int(sys.argv[1]);results=[]
for j in map(int,sys.argv[3:]):
 lo=offset+82*s+1;hi=278;v=run(hi,j,s)
 if v!=20:results.append({'j':j,'high':hi,'verdict':v});continue
 while hi-lo>1:
  mid=(lo+hi)//2;v=run(mid,j,s)
  if v==20:hi=mid
  elif v==10:lo=mid
  else:break
 if hi==lo+1:
  assert run(hi,j,s,True)==20
  assert run(lo,j,s,True)==10
 results.append({'j':j,'last_model':lo,'first_excluded':hi,'boundary_exact':hi==lo+1})
 print('boundary',s,results[-1],flush=True)
 (d/('edge83-results-'+str(s)+'-'+str(offset)+'-'+sys.argv[3]+'.json')).write_text(json.dumps(results,indent=2)+'\n')
