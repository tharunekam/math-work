"""Check short deterministic AP packings on every nontrivial maximal pair."""
import csv,gzip,json
from hashlib import sha256
from itertools import permutations
from pathlib import Path

base=Path(__file__).resolve().parent/'biclique_verified'
pairs=[tuple(map(int,(r['even'],r['left'],r['right']))) for r in csv.DictReader((base/'nontrivial-closures.tsv').open(),delimiter='\t')]
known=json.loads(gzip.decompress((base/'minimum-quarter-packings.json.gz').read_bytes()))
target=set(map(tuple,known['residuals']));points=sorted({x for _,x,y in pairs}|{y for _,x,y in pairs})
rows=[(sum(1<<(a+d*j) for j in range(4)),a,d) for d in range(1,8) for a in range(23-3*d)]
limits={}
for mode in ('step_start','start_step','end_step','center_step'):
 for sa,sd in [(1,1),(-1,1),(1,-1),(-1,-1)]:
  def key(ad):
   _,a,d=ad
   return {'step_start':(sd*d,sa*a),'start_step':(sa*a,sd*d),'end_step':(sa*(a+3*d),sd*d),'center_step':(sa*(2*a+3*d),sd*d)}[mode]
  order=sorted(rows,key=key);name=f'{mode}_{sa}_{sd}';vals={}
  for m in points:
   used=0;count=0
   for row,a,d in order:
    if row&m==row and not used&row:
     used|=row;count+=1
     if count==3:break
   vals[m]=m.bit_count()-count
  limits[name]=vals
report={}
for n,vals in limits.items():
 residuals=[p for p in pairs if min(14,vals[p[1]])+min(13,vals[p[2]])>17];assert target<=set(residuals);report[n]=len(residuals)
print(sorted(report.items(),key=lambda p:p[1]),flush=True)
from itertools import combinations
best=None
for n in range(1,4):
 for names in combinations(limits,n):
  vals={m:min(limits[key][m] for key in names) for m in points}
  left=set(p for p in pairs if min(14,vals[p[1]])+min(13,vals[p[2]])>17)
  if left==target:best=names;break
 if best:break
record={'nontrivial_closures':len(pairs),'simple_orders':report,'sufficient_orders':best,'residuals':sorted(target),'maximum_rows_per_greedy_packing':3,'kernel_checked':False};(base/'greedy-quarter-audit.json').write_text(json.dumps(record,indent=2)+'\n');print(best)
