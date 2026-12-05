"""Check whether a 139-cell sparse half can hit every designated half-progression."""
from pathlib import Path
import json,sys,hashlib,time,subprocess,os
d=Path(__file__).resolve().parent;catalogue,side,kind=sys.argv[1:4];require_exact=int(sys.argv[4]);budget=int(sys.argv[5]);trace=len(sys.argv)>6
C=json.loads((d/('blue-cover-'+catalogue+'.json')).read_text());iSide=0 if side=='even' else 1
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


windows={'uniform':[(17,1),(34,2),(51,3),(62,4),(73,5),(85,6),(102,8)],'global69':[(17,1),(34,2),(51,3),(62,4),(69,5),(85,6),(102,8)],'sharp':[(17,1),(34,2),(51,3),(62,4),(69,5),(83,6),(93,7),(102,8),(115,9),(124,10),(133,11)]}[kind]
counter=count_grid(list(range(1,140)),12)
if require_exact:add(counter[139][12])
add(-139)
parts=[]
for a,step in C['progressions']:
 parts.append({p//2+1 for p in [a+j*step for j in range(17)] if p%2==iSide})
mask=int(os.environ["W117_FORBIDDEN_MASK"])
assert 0<mask<(1<<len(parts))
maxs=[mask]
abstra=[sorted(r) for k,r in enumerate(parts) if mask & (1<<k)]
for clause in abstra:
 add(*clause)
stem=d/(f'forbidden-{catalogue}-{side}-{kind}-{require_exact}-{mask}');cnf=stem.with_suffix('.cnf')
cnf.write_text(f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
exe=os.environ.get('W117_CADICAL','/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical')
cmd=[exe,'-c',str(budget)]+(['--lrat','--no-binary'] if trace else [])+[str(cnf)]+([str(stem.with_suffix('.lrat'))] if trace else [])
t=time.monotonic()
with stem.with_suffix('.log').open('w') as log:q=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
record={'catalogue':C['catalogue'],'rows':len(rows),'variables':n,'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'catalogue_blue_rows':C['progressions'],'maxima':maxs,'side':side,'windows':windows,'shape_clauses':abstra,'require_exact':require_exact,'result':q.returncode,'elapsed':round(time.monotonic()-t,2)}
if q.returncode==10:
 vs=[int(x) for l in stem.with_suffix('.log').read_text().splitlines() if l.startswith('v ') for x in l.split()[1:]]
 val={abs(x):x>0 for x in vs if x};r=[i for i in range(139) if val[i+1]]
 assert all(any(val[abs(x)]==(x>0) for x in clause) for clause in rows)
 record['actual_half_model']=r
if trace:record['lrat_bytes']=stem.with_suffix('.lrat').stat().st_size
stem.with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n')
print(side,kind,require_exact,'clauses',len(rows),'signatures',len(maxs),'verdict',q.returncode,'time',record['elapsed'],'sample',record.get('actual_half_model'),flush=True)
