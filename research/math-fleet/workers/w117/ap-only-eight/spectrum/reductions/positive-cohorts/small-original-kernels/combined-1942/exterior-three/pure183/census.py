from shape import solve,arithmetic
from pathlib import Path
import json,subprocess,hashlib
p=Path('/home/agent/w117-ext3-2188/shapes');initial=json.loads((p/'frontier.json').read_text())
shape=initial['full_seed'];at={x:1<<i for i,x in enumerate(shape)}
def mask(q): return sum(at[x] for x in q if x in at)
def cells(m): return [x for i,x in enumerate(shape) if m&(1<<i)]
A={};U={}
def ingest(case):
 if case['n']!=183:return
 if case['exit']==10:
  m=mask(case['red']);A[m]=case
 elif case['exit']==20:
  m=mask(case['seeds']);U[m]=case
for case in initial['records']:ingest(case)
calls=0
for m in sorted(range(8192),key=lambda m:(-m.bit_count(),m)):
 if any((s&m)==m for s in A) or any((r&m)==r for r in U):continue
 for cap in [5000,40000,200000]:
  v=solve(183,cells(m),cap)
  if v['exit'] in [10,20]:break
 if v['exit'] not in [10,20]:raise ValueError(('undecided',m))
 ingest(v);calls+=1
 if calls%10==0: print('accepted',calls,len(A),len(U),flush=True)
minimal=sorted(r for r in U if all((t&r)!=t for t in U if t!=r))
maximal=sorted(q for q in A if all((t&q)!=q for t in A if t!=q))
assert all(not any((s&u)==u for u in minimal) for s in maximal)
count={'sat':0,'unsat':0}
for m in range(8192):
 a=any((s&m)==m for s in maximal); u=any((r&m)==r for r in minimal);assert a!=u,(m,a,u)
 count['sat' if a else 'unsat']+=1
for u in minimal:
 case=U[u];cm=p/(case['key']+'.cnf');proof=p/(case['key']+'.lrat');lr='/workspace/scratch/3a5d334baf73/green17-analytic/runtime/lrat-trim/lrat-trim'
 r=subprocess.run([lr,'--forward','--no-trim','--rup',str(cm),str(proof)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 assert r.returncode==20,r.stdout.decode()
 case['external_stdout']=r.stdout.decode();case['external_exit']=20
for s in maximal:
 case=A[s]; reds=set(case['red']);assert all(any((l>0)==(abs(l) in reds) for l in row) for row in arithmetic(183));assert mask(reds)==s
out={'size':183,'shape':shape,'sat_at_182':next(v for v in initial['records'] if v['n']==182 and v['exit']==10 and v['seeds']==shape),'subsets':8192,'counts':count,'additional_queries':calls,'minimal_unsat':[dict(mask=r,seed=cells(r),certificate=U[r]) for r in minimal],'maximal_sat':[dict(mask=s,seed=cells(s),model=A[s]['red']) for s in maximal]}
(p/'complete-antichain.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'counts':count,'minimal':[(r,cells(r)) for r in minimal],'maximal':len(maximal),'solver_calls':calls}),flush=True)
