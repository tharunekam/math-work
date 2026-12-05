"""Exclude every enumerated twelve-red set from a 139-cell exact-population instance.

The clauses blocking a twelve-set are valid when the red set has size twelve and differs from it.
"""
from pathlib import Path
import hashlib,json,os,subprocess,sys,time
d=Path(sys.argv[1]).resolve()
data=d/'full.uniform.txt'
assert hashlib.sha256(data.read_bytes()).hexdigest()=='a55fb17325c2369bb961805617e3152ced23ab1eac50e0014a6ca37b493062e1'
rows=[[-(1+a),-(1+a+t),-(1+a+2*t)] for t in range(1,70) for a in range(139-2*t)]
rows += [[1+a+j*t for j in range(17)] for t in range(1,9) for a in range(139-16*t)]
n=139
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


windows=[(17,1),(34,2),(51,3),(62,4),(73,5),(85,6),(102,8)]
counter=count_grid(list(range(1,140)),12)
add(counter[139][12])
add(-139)
patterns=[tuple(map(int,r.split())) for r in data.read_text().splitlines()]
assert len(set(patterns))==len(patterns)==7258
for p in patterns:
 assert tuple(sorted(set(p)))==p and len(p)==12 and p[0]>=0 and p[-1]<138
 add(*[-(i+1) for i in p])
base=d/'unlisted-exact12'
cnf=base.with_suffix('.cnf');budget=int(sys.argv[2]);trace=len(sys.argv)>3
cnf.write_text(f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,l))+' 0\n' for l in rows))
exe=os.environ.get('W117_CADICAL','/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical')
cmd=[exe,'-c',str(budget)]+(['--lrat','--no-binary'] if trace else [])+[str(cnf)]+([str(base.with_suffix('.lrat'))] if trace else [])
start=time.monotonic()
with base.with_suffix('.log').open('w') as log:q=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
report={'command':cmd,'variables':n,'rows':len(rows),'patterns':len(patterns),'source_sha256':hashlib.sha256(data.read_bytes()).hexdigest(),'formula_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'solver_exit':q.returncode,'seconds':round(time.monotonic()-start,3)}
if q.returncode==10:
 vals=[int(x) for r in base.with_suffix('.log').read_text().splitlines() if r.startswith('v ') for x in r[2:].split()];v={abs(l):l>0 for l in vals if l}
 assert all(any(v[abs(l)]==(l>0) for l in row) for row in rows)
 report['unlisted_pattern']=[a for a in range(139) if v[a+1]]
base.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
